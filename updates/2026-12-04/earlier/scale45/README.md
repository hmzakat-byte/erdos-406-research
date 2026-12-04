# Checking $4\cdot3^{45}\le n\le2\cdot3^{46}$

Positions count from zero at the units trit. A clean word contains only 0 and 1.

**Result of this run.** Every exponent from 11,817,250,826,203,334,794,572 through 17,725,876,239,305,002,191,858 inclusive gives a power of two with a ternary 2 among its lowest 126 digits. This joins the previous verification without a gap, adding 5,908,625,413,101,667,397,286 exponents. Combining with the prior work leaves only 0, 2 and 8 through the new endpoint. No universal cutoff follows.

**Sharpness.** Exactly one exponent in this interval needs all 126 digits. At $n=14{,}102{,}516{,}340{,}840{,}694{,}220{,}838$ the first 2 is at position 125. This can be checked independently with a single modular power.

```python
n = 14102516340840694220838
x = pow(2, n, 3**126)
for i in range(125):
    assert x % 3 != 2
    x //= 3
assert x == 2
```

## Recorded counts

| Stage | Count |
|---|---:|
| Completed jobs | 131,072 |
| Low parts at depth 27 | 134,217,728 |
| Table entries visited, including boundary extras | 1,220,300,215,457 |
| Passed range and first mask | 17,043,552,467 |
| Passed second mask | 296,116,720 |
| Direct modular tests after third mask | 5,143,675 |
| Actually clean through position 89 | 628,454 |
| Actually clean through position 125 | 0 |

## What the program covers

The new computation covers the closed interval from $B=4\cdot3^{45}$ to $E=2\cdot3^{46}$. The lower endpoint overlaps the prior bound and first hits at position 46. Odd exponents end in 2. For even exponents below $E$, write
$$
 n=B+2(r+3^{27}u),\qquad 0\le r<3^{27},\quad 0\le u<3^{18}.
$$
The endpoint $E$ is tested separately. It first hits at position 48. Positions start at zero.

This is a new run adapting the [previous range algorithm](https://github.com/hmzakat-byte/erdos-406-research/blob/f6671008b83de80d473e02a555074957f3680ffe/verification/range/band.cpp). The combined statement uses [Saye's verification](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.html) through $2\cdot3^{45}$ and the [previous project preprint](https://aixiv.online/abs/2612.01663) through $B$. Those ranges were not rerun here. The new run has no independent full replication or end-to-end formal verification. Work counts below are deterministic. No random-digit assumption enters.

### 1. Exact lifting and linear congruence

Cubing gives $4^{3^i}=1+3^{i+1}h_i$ with $h_i\equiv1\bmod3$. Choosing trit $i$ of $r$ adds that value modulo 3 to output trit $i+1$, fixing earlier trits. Exactly two choices avoid 2. The first 17 binary output choices give 131,072 jobs. Each visits 1,024 leaves after ten additional choices. This covers all $2^{27}$ low parts that survive the first 28 output trits.

Put $Q=3^{28},\ X=2^B4^r\bmod3^{196},\ h=h_{27}$. By the binomial theorem the output above the lowest 28 trits satisfies
$$
 \lfloor2^n/Q\rfloor\equiv a+bu+c\binom u2+d\binom u3\pmod{3^{62}},
$$
where $a=\lfloor X/Q\rfloor,\ b=Xh,\ c=XQh^2,\ d=XQ^2h^3$. Higher terms vanish since they contain $Q^3$. Computing $h\bmod3^{168}$ is sufficient.

Modulo $R=3^{27}$ only the linear terms remain. A clean block must equal $w+FW$, where $F=3^{10}$ and $w,W$ range over all clean 10- and 17-trit words. Put $I=b^{-1}\bmod R,\ M=3^{17},\ y=I(w-a)\bmod R$. Then necessarily
$$
 v=y\bmod F,\quad s=-\lfloor y/F\rfloor\bmod M,\quad
 \Delta=(IW-s)\bmod M,\qquad u=v+F\Delta,\quad \Delta<3^8 .
$$
All residues are least nonnegative. The inverse modulo $M$ is constant within a job, as its low output is fixed. The program checks that equality at each leaf. The table of $IW\bmod M$ uses 59,049 bins of width 2,187. The required circular interval has length exactly three bin widths, so four consecutive bins starting with the bin of $s$ cover it. Duplicated initial bins handle wraparound. Negative unsigned differences wrap far above the cutoff and are rejected. Every genuine candidate is generated exactly once.

### 2. Conservative filters with integer error bounds

For $l=38,50,62$, divide the displayed polynomial by $3^l$ and take fractional part. The leading $11,12,12$ fractional trits respectively cover output positions 55–65, 66–77 and 78–89. For the first two tests the cubic vanishes. In the first test the quadratic multiplier can use $v$ instead of $u$, because their difference is divisible by $3^{10}$, 2 is invertible and $3^{28}\mid c$.

Round the fractional part of each coefficient down to $p=64,114,114$ binary places respectively. Before reduction around the circle the first error is below
$$
 (1+u+\binom v2)2^{-64}<2^{-18}.
$$
Both later errors are below
$$
 (1+u+\binom u2+\binom u3)2^{-114}<2^{-18}.
$$
These follow from $u<3^{18},v<3^{10}$. For each clean word $z$ of width $m$, the mask accepts all bins from $\lfloor Kz/3^m\rfloor-1$ to $\lfloor K(z+1)/3^m\rfloor$ inclusive modulo $K=2^{18}$. This includes every estimate that could round down from a genuine clean block, even across zero. Therefore each discarded candidate already has a 2 at or before position 89.

The phase routine computes coefficient floors exactly in chunks of up to seven trits, using $\lfloor(\lfloor t\rfloor+b)/q\rfloor=\lfloor(t+b)/q\rfloor$ for integral $b,q>0$. Its intermediate is below $2187\cdot2^{114}$. Unsigned products in the final phase sums intentionally wrap. The low 64 or 114 bits remain exact. Ordinary binomial multipliers are formed before that wrap with sufficient width. Residue multiplication uses 14 limbs in radix $3^{14}$. Carry-inclusive convolution is bounded by $14(3^{14})^2<2^{49}$. The maximum number of table entries examined is at most $2^{55}$. The verifier checks the histogram sum against the 64-bit final count in each batch. This also detects wrap in any 32-bit histogram counter.

### 3. Direct checks and reproducibility

Every final candidate is recomputed modulo $3^{196}$ from five 9-trit exponent chunks. Failure to find a 2 stops the program. Since every first hit at position 90 or later must reach this stage, the maximum reported here is the exact worst case and all histogram rows from 90 upward are complete. Earlier histogram rows count only final candidates.

## Why the early histogram rows are restricted

Suppose the trits preceding the current mask are clean. For a mask of width $m$, write the exact phase as $(H+f)/D$ with $D=3^m$, the tested word $H$, and $0\le f<1/2$ from the lower trits of the polynomial. The units discarded by dividing $2^n$ by $Q$ play no part here. An accepted bin for a clean word $z$ gives, up to a circular shift by a multiple of $D$,

$$
 -2D/K \le H+f-z < 1+D/K+D\,2^{-25}.
$$

Indeed the leftmost bin can begin less than two bins below $z/D$ and the rightmost ends at most one bin above $(z+1)/D$. The coefficient error estimates above give the stronger common bound $2^{-25}$ directly using $u<2^{30}$ and $v<3^{10}$.

For $m=11$ this yields $-1\le H-z\le1$. If the bottom trit of $H$ is clean, the units trits of both words lie in $\{0,1\}$ and a boundary between consecutive groups of three cannot intervene. The higher trits agree. For $m=12$ it yields $-4\le H-z\le3$. If the bottom two trits of $H$ are clean, the bottom residues of both words lie in $[0,4]$ modulo 9. Crossing a boundary would require a distance of at least 5. Again the higher trits agree.

Thus the only possible first-hit positions below 90 in the final histogram are 55, 66, 67, 78 and 79. The verifier checks this.

## How to check the computation

Run these commands in this directory. Use Python 3.10 or later with assertions enabled. The verifier uses only the standard library. The C code needs GCC or Clang with unsigned 128-bit integers, 8-bit bytes, 32-bit `unsigned int` and 64-bit `unsigned long long`. The recorded run used Clang 15.0.1 on x86-64 Windows with the optimization flags below, Python 3.12.10 and eight workers. The C computation is preserved and the Python driver combines the checks for this release.

~~~sh
python3 verify.py
cc -std=c11 -O3 -march=native scan.c -o scan
python3 verify.py controls
python3 verify.py replay --batch 0
python3 verify.py replay --jobs 8
~~~

On Windows build `scan.exe`. Pass `--exe PATH` if the executable is elsewhere. Omit `-march=native` if necessary.

- The default audit reads `batches.txt.gz` directly. It checks the SHA-256 of the uncompressed text, the partition into 512 ordered batches of 256 jobs, the work totals and the histograms. Python modular powers verify one maximizing witness per batch, its job range and the three interval boundary checks.
- `controls` checks every final candidate in six selected jobs by direct modular powering. For one low part per job a separate Python tree tries all three choices at each step, producing 262,144 clean lifts through 46 trits. Python evaluates all in-range lifts and compares the entire set surviving 90 trits to the C output.
- `replay --batch 0` reruns one batch. Choose any first job number from 0 to 130816 in steps of 256.
- `replay --jobs 8` recomputes every batch without caching and compares each report line with the archive. Adjust the worker count as needed. A successful full replay ends with `PASS full fresh C replay matched all 512 batches`.

To inspect the original reports as one ASCII file, use `gzip -dc batches.txt.gz > batches.txt`. Blank lines separate batches. Each header has the following fields.

~~~text
PASS multiplier first_job end_job leaves boxes mask1 mask2 direct clean90 max_position r u
~~~

Jobs are numbered from zero and the end is exclusive. The multiplier is $B/(2\cdot3^{45})$. The six counters follow the table above from low parts through survivors of 90 trits. The last two fields specify a maximizing exponent by the formula for $n$. Each following pair gives a first-hit position and its nonzero direct-stage count.

The archive audit and independent sample trees are consistency checks. The exhaustive claim depends on the coverage argument and the full C computation. There is no claim of an independent full implementation or formal verification.
