#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
sha256sum --quiet -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in nyx/runs shift/verify point/trade average/average amplify/labels amplify/switch amplify/trails trial/entropy; do
 echo "Replaying $f"
 python3 -B "$f.py" | diff -u "$f.log" -
done
echo 'Recomputing the scan and three large samples.'
g++ -O3 -std=c++17 trial/scan.cpp -lgmpxx -lgmp -o "$tmp/scan"
"$tmp/scan" 65536 | diff -u trial/scan.log -
echo 'Checking all carry thresholds.'
g++ -O3 -std=c++17 shift/horizon.cpp -o "$tmp/horizon"
"$tmp/horizon" 3 16 | diff -u shift/horizon.log -
if [[ -v MATHLIB_PROJECT && -n "$MATHLIB_PROJECT" ]]; then
 bash formal/lean.sh "$MATHLIB_PROJECT"
else
 echo 'Lean skipped. Set MATHLIB_PROJECT to include Lean.'
fi
node lab-check.cjs
if [[ "$#" -gt 0 ]] && [[ "$1" == "--rebuild" ]]; then
 python3 build.py
 python3 check.py
fi
echo 'Requested computations passed.'
