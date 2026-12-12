# Paper 3 · Testing both ends of a power

[Revised paper](../../2026-12-04/paper/intervals.pdf) · [LaTeX](../../2026-12-04/paper/intervals.tex) · [Earlier ranges](../../2026-12-04/) · [Lean theorem map](../../../formalization/)

On $3^{47}<n\le 3^{47}+2\cdot3^{37}$, the first and last 56 ternary digits of $2^n$ together always reveal a 2. The width is sharp. At $n=26589545242573859173826$ the nearest 2 is digit 56 from the left and digit 57 from the right, counting each end from one. Every other exponent in this interval works at width 55. The last 102 digits alone also suffice throughout this interval. Only the trailing guarantee transfers directly to translates by nonnegative multiples of $2\cdot3^{101}$.

Together with earlier checks the inclusive cutoff is **26,589,714,926,769,285,282,513**. The exceptional exponents through it are 0, 2 and 8. The general question remains open.

## Reproduce the result

Run the commands here with Python 3.10 or later, standard library only, assertions enabled. For a single fast check, run `python3 witness.py`. It verifies the extremal digits, total length and integer inequalities for the example in Section 10 without constructing the entire power.

**Full replay.** Use a 64-bit host with a C11 compiler supporting unsigned 128-bit integers, 32-bit unsigned int and 64-bit unsigned long long. Set the environment variable `CC` to the compiler executable if its name differs from `cc` (for example, `clang`). On Windows substitute `python` for `python3`.

~~~sh
python3 replay.py
~~~

This creates a temporary directory, regenerates the leading enclosures, builds both searches, runs 128 jobs per search with up to eight workers, and checks every output file against [logs.zip](logs.zip). It then recomputes both summaries. Only CRLF versus LF is normalized. The expected last line is `Matched all 256 logs, factors.h, ends.md and joint.txt.` This reproduces Scans III and IV. The [earlier replay instructions](../../2026-12-04/) cover the inputs below this interval.

**Verify saved rows without rerunning the searches.** In a fresh copy of this directory, run

~~~sh
python3 -m zipfile -e logs.zip .
python3 ends.py
python3 check_joint.py
~~~

The first checker rewrites [ends.md](ends.md). Compare the second checker's output with [joint.txt](joint.txt). Checking submitted rows alone cannot rule out omissions by the searches. Section 7 explains the enumeration, integer bounds and outward rounding.

| Check | Records and expected result |
|---|---|
| Scan III, `scan.c` and `run.py` | The 128 `partNNN.txt` logs give 141,295 powers clean through 72 trailing digits. Each has a 2 by leading digit 27 and trailing digit 102. |
| Scan IV, `factors.py`, `joint.c` and `run_joint.py` | The 128 `pairNNN.txt` logs retain 531,356 candidates. Exact checking leaves 354,349 clean through 46 trailing and 24 leading digits. Seven also survive Scan III. |
| Joint check | The maximum of the smaller of the two distances is 56, attained exactly once. For trailing widths from 79 onward use the exact table in `ends.md` in place of the final upper bound in `joint.txt`. |

## What Lean checks

The [simultaneous prescription theorem](../../../formalization/Erdos406/TwoEnds.lean) explains why fixed end tests cannot work indefinitely. It has no scan assumptions. Lean also verifies the [paired residue reconstruction](../../../formalization/Erdos406/TwoEndsFold.lean), [coverage and translation deductions](../../../formalization/Erdos406/TwoEndsCoverage.lean) and [sharp-width reduction](../../../formalization/Erdos406/TwoEndsSharp.lean). The latter reductions explicitly take the relevant finite results as inputs. Running the searches remains a separate verification step.

**12 December.** Lean now checks the [leading hit](../../../formalization/Erdos406/LeadingWitnesses.lean) at digit 56 and the [trailing hit](../../../formalization/Erdos406/SharpTail.lean) at digit 57 of the extremal witness. The [new reduction](../../../formalization/Erdos406/SharpVerified.lean) needs only the width-55 scan for the other survivors.

To typeset the paper, run `tectonic intervals.tex` in `updates/2026-12-04/paper/`. PDF metadata and font versions may vary. The repository SHA-256 manifest identifies the distributed files.
