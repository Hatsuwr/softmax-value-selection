"""Check the project, then optionally rebuild the selected statements using Lake."""
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import json
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LOGS = ROOT / "build-logs"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = 55
SELECTED = 264
ENTRY = "Paper15Check"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def read(path):
    return path.read_text(encoding="utf-8")


def pins(installed):
    config = tomllib.loads(read(LEAN / "lakefile.toml"))
    manifest = json.loads(read(LEAN / "lake-manifest.json"))
    require(read(LEAN / "lean-toolchain").strip() == "leanprover/lean4:v4.37.1", "Lean pin changed")
    require(config["defaultTargets"] == [ENTRY], "Entry point changed")
    require(config["name"] == manifest["name"], "Package name mismatch")
    require(config["require"][0]["rev"] == MATHLIB, "Mathlib pin changed")
    deps = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(len(deps) == 9 and deps["mathlib"] == MATHLIB, "Dependency set changed")
    for dep, rev in deps.items():
        require(re.fullmatch("[0-9a-f]{40}", rev), f"Unpinned revision for {dep}")
        if installed:
            package = LEAN / manifest["packagesDir"] / dep
            head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=package, text=True)
            require(head.strip() == rev, f"Revision mismatch for {dep}")
    return {lib["name"] for lib in config["lean_lib"]}


def reports(text):
    rows = []
    for m in re.finditer(r"'(\S+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", text):
        axioms = frozenset((m[2] or "").replace(",", " ").split())
        require(axioms <= STANDARD, f"Unexpected axioms for {m[1]}: {axioms - STANDARD}")
        rows.append((m[1], axioms))
    return rows


def sources(installed=False):
    roots = pins(installed)
    modules = {}
    for root in sorted(roots):
        paths = list((LEAN / root).rglob("*.lean"))
        if (LEAN / (root + ".lean")).exists():
            paths.append(LEAN / (root + ".lean"))
        for path in paths:
            name = ".".join(path.relative_to(LEAN).with_suffix("").parts)
            modules[name] = read(path)
    require(len(modules) == MODULES, "Unexpected number of project modules")
    graph = {}
    for name, text in modules.items():
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|sorryAx|implemented_by|native_decide)\b", code),
                f"Review trusted code or placeholder in {name}")
        imports = re.findall(r"^(?:public )?import +(\S+)", code, re.M)
        for dep in imports:
            require(dep in modules or dep.split(".")[0] in {"Lean", "Mathlib", "Std", "Init"},
                    f"Unresolved import {dep} in {name}")
        graph[name] = [d for d in imports if d in modules]
    list(TopologicalSorter(graph).static_order())
    reached, todo = set(), [ENTRY]
    while todo:
        node = todo.pop()
        if node not in reached:
            reached.add(node)
            todo.extend(graph[node])
    require(reached == set(modules), f"Unreachable modules: {set(modules) - reached}")
    names = re.findall(r"^#check (\S+)$", modules[ENTRY], re.M)
    require(len(names) == len(set(names)) == SELECTED, "Incorrect declaration count")
    require(names == re.findall(r"^#print axioms (\S+)$", modules[ENTRY], re.M), "Unpaired requests")
    reference = read(LEAN / "statements.txt")
    printed = [line.split()[0].split(".{")[0] for line in reference.splitlines()
               if line and not line.startswith((" ", "'"))]
    require(printed == names, "Reference types do not match the entry file")
    expected = reports(read(LEAN / "AXIOMS.txt"))
    require([n for n, _ in expected] == names and reports(reference) == expected,
            "The two reference inventories disagree")
    print(f"Checked {len(reached)} project modules and {len(names)} selected declarations.")
    return reference, expected


def run(args, target):
    proc = subprocess.run(args, cwd=LEAN, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout.decode("utf-8").replace("\r", "")
    (LOGS / target).write_bytes(text.encode("utf-8"))
    if proc.returncode:
        print(text[-4000:])
        raise RuntimeError(f"Command failed. See build-logs/{target}")
    return text


def rebuild():
    LOGS.mkdir(exist_ok=True)
    reference, expected = sources(installed=True)
    version = run(["lean", "--version"], "toolchain.txt")
    require("version 4.37.1," in version and "6be762c4573d" in version, version)
    log = run(["lake", "--offline", "build", ENTRY], "lake.txt")
    require("sorryAx" not in log, "Unexpected placeholder in build log")
    # Support modules can also print reports. Inspect them, but use only
    # the independent entry run to count and compare the selected results.
    reports(log)
    replay = run(["lake", "--offline", "env", "lean", "-s65536", ENTRY + ".lean"], "statements.txt")
    require(reports(replay) == expected, "Axiom replay differs from the reference")
    require(replay.split() == reference.split(), "Statement replay differs from the reference")
    print(f"Lean checked {SELECTED} types and axiom reports against the release.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="Rebuild after fetching the dependencies")
    if parser.parse_args().build:
        rebuild()
    else:
        sources()
