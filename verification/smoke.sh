#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
g++ -DWIDTH=45 -O3 -march=native -fopenmp -std=c++17 range/band.cpp -lgmpxx -lgmp -o "$d/band45"
"$d/band45" 0 128 | tee "$d/sample"
diff -u range/sample.log "$d/sample"
python3 range/degree.py | tee "$d/degree"
diff -u range/degree.log "$d/degree"
echo 'Sample only. Run bash replay.sh for the whole added interval.'
