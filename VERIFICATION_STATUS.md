# Verification and reproduction

[Manuscript](paper/v1/main.pdf) · [Lean guide](lean/README.md) · [Numerical checks](checks/README.md) · [Contributions](PROVENANCE.md)

The [Lean guide](lean/README.md) identifies the statements checked for binary feasibility, estimates for the approximation gap, scalar error bounds, path energies and a conditional rounding inequality. Its [entry file](lean/Paper15Check.lean) prints [theorem types](lean/statements.txt) and [axiom reports](lean/AXIOMS.txt) for 264 declarations, including intermediate lemmas. The formalization covers selected results. The numerical checks include 780 small banks with varying visible sets. The cited hardness assumptions, complexity analysis and calibration results lie outside the formal proofs.

## Reproduce the checks

Run the [example suite](checks/README.md) from the repository root with assertions enabled. Compare its output with the [recorded results](checks/results.txt). The [GitHub workflow](.github/workflows/verify.yml) checks the release inventory, runs the listed arithmetic tests and builds the Lean proofs. The full numerical suite and the PDF build are separate.

## Rebuild the proofs

From the repository root, with Git, Bash, Python 3.12, Lean 4.37.1 and Lake available, run

    bash verification/check.sh

The script checks the nine dependency revisions, the imports of all 55 local source modules and the reachability of every module from the entry point. It fetches the Mathlib cache for that entry, then builds the project offline. It runs the entry file separately and compares all 264 printed types and axiom reports with the reference, ignoring whitespace. Reports from support files do not increase this count. The accepted axioms are propext, Classical.choice and Quot.sound. The workflow retains the build logs for 30 days.

The [Lean guide](lean/README.md#reproduction) gives the individual commands and an optional kernel replay.

## Typeset the paper

Copy [main.tex](paper/v1/main.tex) to an empty directory. With TeX Live 2026 and the packages listed in the preamble, run this command three times in that directory to resolve references.

    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex

The [release hashes](RELEASE_SHA256SUMS) identify the distributed files. Timestamps, document identifiers and font versions can affect the PDF bytes.
