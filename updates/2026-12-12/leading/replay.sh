#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export LC_ALL=C
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 seeds.py >"$work/intervals"
g++ -std=c++17 -Wall -O3 -fopenmp leading.cpp -lgmpxx -lgmp -o "$work/search"
"$work/search" <"$work/intervals" >"$work/results"
diff -u <(sort leading.txt) <(sort "$work/results")
python3 audit.py "$work/results" >"$work/audit.txt"
diff -u audit.txt "$work/audit.txt"
cat "$work/audit.txt"
