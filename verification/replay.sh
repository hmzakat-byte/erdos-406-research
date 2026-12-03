#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}"
g++ -DWIDTH=45 -O3 -march=native -fopenmp -std=c++17 range/band.cpp -lgmpxx -lgmp -o "$d/band45"
"$d/band45" | tee "$d/run"
diff -u range/double.log "$d/run"
python3 range/degree.py | tee "$d/degree"
diff -u range/degree.log "$d/degree"
python3 audit/controls.py | tee "$d/controls"
diff -u audit/controls.log "$d/controls"
echo 'Upper interval, degree, endpoint and controls matched.'
