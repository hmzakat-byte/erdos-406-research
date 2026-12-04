# Checking $2\cdot3^{46}\le n\le3^{47}$

Positions count from zero at the units trit. A clean word contains only 0 and 1.

**Result.** Every exponent from 17,725,876,239,305,002,191,858 through 26,588,814,358,957,503,287,787 inclusive has a ternary 2 in its power of two. This closes the second block at scale 46. Combined with the earlier work, the only exceptions through $3^{47}$ are $n=0,2,8$. This adds 8,862,938,119,652,501,095,929 consecutive exponents, a 50% increase in the upper bound. There is no universal cutoff here.

**Sharp suffix bound for the newly scanned block.** All first hits are within the lowest 123 trits. Exactly one exponent needs position 122,
$$
 n=19{,}316{,}637{,}999{,}744{,}925{,}051{,}710.
$$
Verify this witness directly with

```python
n = 19316637999744925051710
x = pow(2, n, 3**123)
for _ in range(122):
    assert x % 3 != 2
    x //= 3
assert x == 2
```

## Run summary

| Stage | Count |
|---|---:|
| Jobs | 131,072 |
| Low parts | 134,217,728 |
| Table entries visited | 1,220,299,457,790 |
| Passed first filter, including padding | 15,872,251,253 |
| Passed second filter, in range | 275,706,803 |
| Direct modular tests | 4,790,258 |
| Actually clean through position 89 | 942,070 |
| Actually clean through position 122 | 0 |

## Coverage

Write $B=2\cdot3^{46}$ and $E=3^{47}$. The [preceding check](../scale45/README.md) gives the result through $B$ and lists the earlier sources. This computation adapts [the previous range algorithm](https://github.com/hmzakat-byte/erdos-406-research/blob/f6671008b83de80d473e02a555074957f3680ffe/verification/range/band.cpp). It includes $B$, whose first hit is at position 48. Odd exponents, including $E$, end in 2. The last even exponent $E-1$ first hits at position 52.

For even exponents, write
$$
 n=B+2(r+3^{27}u),\quad 0\le r<3^{27},\quad 0\le 2(r+3^{27}u)<3^{46}.
$$
This makes the new band one and a half times the size of the last scan. The code uses an additional linear trit and explicitly handles the partial last row.

**Exact lift.** Cubing gives $4^{3^i}=1+3^{i+1}h_i$ with $h_i\equiv1\bmod3$. Adding a trit at exponent position $i$ adds that value modulo 3 at output position $i+1$, fixing earlier trits. Two choices survive at each step. The first 17 binary output choices label 131,072 jobs. Each visits another ten binary choices, accounting for all $2^{27}$ low parts that can survive trits 0 through 27.

**Linear block.** Put $Q=3^{28}, X=2^B4^r\bmod3^{196}, h=h_{27}$. Above the first 28 trits, the binomial expansion gives
$$
 \lfloor2^n/Q\rfloor\equiv a+bu+c\binom u2+d\binom u3\pmod{3^{62}},
$$
where $a=\lfloor X/Q\rfloor,\ b=Xh,\ c=XQh^2,\ d=XQ^2h^3$. Later terms vanish since they contain $Q^3$. Computing $h\bmod3^{168}$ suffices. Modulo $Q$ only the linear terms remain. A clean block has form $w+FW$ with $F=3^{10}$ and clean words of widths 10 and 18. Set
$$
 I=b^{-1}\bmod Q,\quad M=3^{18},\quad y=I(w-a)\bmod Q,\quad v=y\bmod F,\quad s=-\lfloor y/F\rfloor\bmod M .
$$
Then $u=v+F\Delta$ with $\Delta=(IW-s)\bmod M$ in least nonnegative residues. This is exact since $u<Q$. The bound on $u$ implies $\Delta<9842$. The cutoff is exactly $u<\lfloor3^{19}/2\rfloor$, or equality with $r\le\lfloor3^{27}/2\rfloor$.

The inverse modulo $M$ is fixed within each job by the first 18 output digits. The program checks this for every leaf. It bins all $IW\bmod M$ in 177,147 bins of width 2,187. Six consecutive bins cover the required circular interval, including a partial first bin. A copied prefix handles wraparound. Negative unsigned differences wrap above the cutoff. Thus every true candidate is generated once.

**Conservative filters.** For $l=38,50,62$, take the fractional part after dividing the polynomial by $3^l$. The first $11,12,12$ fractional trits respectively cover positions 55–65, 66–77 and 78–89. The first test overlaps the linear block by one trit. The cubic drops from the first two tests. For the first test replace $u$ by $v$ in the quadratic term because $3^{10}\mid u-v$ and $3^{28}\mid c$.

Round each fractional coefficient down to $64,114,114$ binary places respectively. Before reduction around the circle the first error is less than $(1+u+\binom v2)2^{-64}$, and the two later errors are less than $(1+u+\binom u2+\binom u3)2^{-114}$. All are below $2^{-18}$, using $u<2^{30}, v<3^{10}$. For every clean word $z$ of width $m$, the mask accepts bins from $\lfloor Kz/3^m\rfloor-1$ to $\lfloor K(z+1)/3^m\rfloor$ inclusive modulo $K=2^{18}$. This covers every downward rounding from a clean block, including wraparound. Rejected exponents in the target range have a 2 by position 89.

Coefficient floors are computed exactly in chunks of at most seven trits, using the nested floor identity for integer division. The largest intermediate is below $2187\cdot2^{114}$. Unsigned wrap in the phase sums preserves the relevant low bits. Ordinary binomial multipliers are formed before that wrap. Multiplication modulo $3^{196}$ uses 14 limbs in radix $3^{14}$, with carry-inclusive convolution below $14(3^{14})^2<2^{49}$. Inverse products fit in 128 bits, and the total table visits are at most $2^{56}$.

**Final test.** Recompute every remaining candidate directly modulo $3^{196}$ using six 9-trit exponent chunks. Abort if no 2 occurs. Thus the histogram is complete for all first-hit positions at least 90. Earlier rows count only final candidates. The first mask work count includes padding before the exact last-row cutoff.

The verifier compares the histogram sum against the 64-bit final count in each batch. This also detects wrap in any 32-bit histogram counter.

## Why the early histogram rows are restricted

Suppose the trits preceding the current mask are clean. For a mask of width $m$, write the exact phase as $(H+f)/D$ with $D=3^m$, the tested word $H$, and $0\le f<1/2$ from the lower trits of the polynomial. The units discarded by dividing $2^n$ by $Q$ play no part here. An accepted bin for a clean word $z$ gives, up to a circular shift by a multiple of $D$,

$$
 -2D/K \le H+f-z < 1+D/K+D\,2^{-25}.
$$

Indeed the leftmost bin can begin less than two bins below $z/D$ and the rightmost ends at most one bin above $(z+1)/D$. The coefficient error estimates above give the stronger common bound $2^{-25}$ directly using $u<2^{30}$ and $v<3^{10}$.

For $m=11$ this yields $-1\le H-z\le1$. If the bottom trit of $H$ is clean, the units trits of both words lie in $\{0,1\}$ and a boundary between consecutive groups of three cannot intervene. The higher trits agree. For $m=12$ it yields $-4\le H-z\le3$. If the bottom two trits of $H$ are clean, the bottom residues of both words lie in $[0,4]$ modulo 9. Crossing a boundary would require a distance of at least 5. Again the higher trits agree.

Here position 55 is already clean by the linear block. Thus the only possible first-hit positions below 90 in the final histogram are 66, 67, 78 and 79. The verifier checks this.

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
- `controls` checks every final candidate in six selected jobs by direct modular powering. For one low part per job a separate Python tree tries all three choices at each step, producing 524,288 clean lifts through 47 trits. Python evaluates all in-range lifts and compares the entire set surviving 90 trits to the C output.
- `replay --batch 0` reruns one batch. Choose any first job number from 0 to 130816 in steps of 256.
- `replay --jobs 8` recomputes every batch without caching and compares each report line with the archive. Adjust the worker count as needed. A successful full replay ends with `PASS full fresh C replay matched all 512 batches`.

To inspect the original reports as one ASCII file, use `gzip -dc batches.txt.gz > batches.txt`. Blank lines separate batches. Each header has the following fields.

~~~text
PASS multiplier first_job end_job leaves boxes mask1 mask2 direct clean90 max_position r u
~~~

Jobs are numbered from zero and the end is exclusive. The multiplier is $B/(2\cdot3^{45})$. The six counters follow the table above from low parts through survivors of 90 trits. The last two fields specify a maximizing exponent by the formula for $n$. Each following pair gives a first-hit position and its nonzero direct-stage count.

The archive audit and independent sample trees are consistency checks. The exhaustive claim depends on the coverage argument and the full C computation. There is no claim of an independent full implementation or formal verification.
