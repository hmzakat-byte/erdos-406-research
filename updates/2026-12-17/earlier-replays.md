# Replay of earlier results on 17 December 2026

The clean starting point was [commit a7102508](https://github.com/hmzakat-byte/erdos-406-research/tree/a710250848c29f7c01d6f17a8aae23adb9ea0d2d). The commands below run against that revision on 64-bit Linux. These tests used Python 3.12.16 and NumPy 2.3.5 with assertions enabled, GCC, OpenMP and GMP.

| Check | Evidence reproduced |
|---|---|
| Input integrity | All 239 repository entries and all 80 entries in the formalization checksum list matched. The lists overlap. |
| Paper 1 | The smoke run matched the report for jobs 0 through 127, including 131,072 bases and 11,407 exact tests. The degree and endpoint checks matched. The separate controls recovered 21 known or planted positives and checked three genuine slices, each with 262,144 suffixes. |
| Paper 3, endpoints and windows | The endpoint and window quick checks passed. The four template checks passed. The rounding audit covered 462 patterns and 71,998 vectors. The two examples each passed 21,632 edits and 14,632 shifts. |
| Leading digits | A fresh full search over 2,147,483,643 visits reproduced all 99 distinct flagged indices, the examples requiring 79 and 76 digits and 8,271 carry comparisons. |
| Paper 4 | Both reference outputs matched, including the two polynomial weights and a block of 19,683 exponents beginning at 10¹⁰⁰ + 13,679. |
| Paper 2 | All ten principal numerical outputs matched their references. The final rational comparison places the proposed exponent between 0.547722971917757 and 0.547722971917758. These tests do not establish estimate (W) or the full analytic proof. |
| Paper 3, scales 45 and 46 | Each audit checked all 512 archived batches, counts, maxima and boundaries. The recorded unique maxima were 125 and 122, with positions counted from zero. Six sampled jobs at each scale passed independent lift-tree checks. Fresh batch 0 at each scale matched the 256 archived jobs in that batch. |
| Paper 3, two ends | The direct witness check confirmed the first 2 at leading digit 56 and trailing digit 57, counting from one. All 256 job logs passed the saved-row audits. The factors table and both summaries matched. Of 531,356 reported candidates in Scan IV, 354,349 passed both digit filters. Exactly seven also appeared among the 141,295 Scan III candidates. The unique recorded symmetric maximum was 56. |
| Two-ended samples | Fresh C11 runs matched six job logs per scan, including the jobs containing the recorded leading, trailing and symmetric width witnesses. The samples also cover the minimum and maximum row counts of both searches. |

This replay checks selected earlier computations. It does not recompute the full historic bands, generate all three-window trees or repeat both full two-ended enumerations. Archived counts and witnesses cannot establish that an enumeration omitted no candidate. The selected checks neither extend the contiguous verified range nor prove the conjecture.

The [new searches](stopping/) use separate programs. All four were replayed in full. The [Lean audit](../../formalization/) covers the updated code. Its 208 selected declarations include nine added in this revision.

## Commands

From the repository root at the stated commit, use the commands below. The scratch directory keeps regenerated summaries separate from their references. The commands may also be run in parallel in separate processes.

~~~bash
#!/usr/bin/env bash
# Run in a new copy of the repository rooted at commit a7102508.
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
sha256sum -c SHA256SUMS > "$work/manifest"
(cd formalization && sha256sum -c SHA256SUMS) > "$work/lean-manifest"
wc -l "$work/manifest" "$work/lean-manifest"
bash verification/smoke.sh
python3 -B verification/audit/controls.py | diff --strip-trailing-cr -u verification/audit/controls.log -
python3 -B counting/checks/shared_check.py | tee "$work/counting"
python3 -B - "$work/counting" <<'PYCOUNT'
from pathlib import Path
import re, sys
output = Path(sys.argv[1]).read_text()
marker = 'All numerical checks for the refined count passed.\n'
assert output.endswith(marker)
pieces = re.split(r'^Checking ([a-z_]+)\n', output[:-len(marker)], flags=re.M)
assert len(pieces) == 21
for name, text in zip(pieces[1::2], pieces[2::2]):
    reference = Path('counting/checks/expected', name + '.log').read_text()
    if reference == text:
        print(name, 'matches')
    else:
        raise RuntimeError(name + ' differs from the saved output')
PYCOUNT
(cd updates/2026-12-04/uniform-blocks
 python3 -B verify.py | diff --strip-trailing-cr -u expected.txt -
 python3 -B example.py | diff --strip-trailing-cr -u example-expected.txt -)
(cd updates/2026-12-04/endpoint
 python3 -B check.py | diff --strip-trailing-cr -u quick-check.txt -
 python3 -B six_templates.py)
(cd updates/2026-12-04/windows
 python3 -B check.py | diff --strip-trailing-cr -u audit-result.txt -
 python3 -B verify.py | diff --strip-trailing-cr -u examples.txt -)
OMP_NUM_THREADS=3 bash updates/2026-12-12/leading/replay.sh
python3 -B updates/2026-12-12/leading/audit.py updates/2026-12-12/leading/leading.txt | diff --strip-trailing-cr -u updates/2026-12-12/leading/audit.txt -
for i in 45 46; do
 (cd updates/2026-12-04/earlier/scale$i
  python3 -B verify.py
  cc -std=c11 -O3 -march=native scan.c -o "$work/scan$i"
  python3 -B verify.py controls --exe "$work/scan$i"
  python3 -B verify.py replay --batch 0 --exe "$work/scan$i")
done
cp -a updates/2026-12-05/two-ends "$work/ends"
(cd "$work/ends"
 python3 -B witness.py
 python3 -B factors.py
 python3 -m zipfile -e logs.zip .
 python3 -B ends.py
 python3 -B check_joint.py | diff --strip-trailing-cr -u joint.txt -
# Run inside the extracted two-ends directory with the regenerated factors.h.
cc -std=c11 -O3 scan.c -o scan
cc -std=c11 -O3 joint.c -o joint
for j in 0 4 18 46 120 127; do
    ./scan "$j" 128 | diff -u --strip-trailing-cr "$(printf 'part%03d.txt' "$j")" -
    echo "Scan III job $j matched"
done
for j in 0 5 40 63 80 127; do
    ./joint "$j" 128 | diff -u --strip-trailing-cr "$(printf 'pair%03d.txt' "$j")" -
    echo "Scan IV job $j matched"
done
)
diff --strip-trailing-cr -u updates/2026-12-05/two-ends/factors.h "$work/ends/factors.h"
diff --strip-trailing-cr -u updates/2026-12-05/two-ends/ends.md "$work/ends/ends.md"
echo "Selected replays passed."
~~~
