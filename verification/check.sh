#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONUTF8=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -I -B -S verify.py
python3 -I -B -S verification/check.py
mkdir -p build-logs
(
  cd lean
  lean --version | tee ../build-logs/toolchain.txt
  grep -F 'version 4.37.1,' ../build-logs/toolchain.txt | grep -F '6be762c4573d'
  lake exe cache get Paper15Check.lean 2>&1 | tee ../build-logs/cache.txt
)
python3 -I -B -S -u verification/check.py --build 2>&1 | tee build-logs/compile.txt
python3 -I -B -S verify.py
