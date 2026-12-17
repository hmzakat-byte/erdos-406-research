# How far can the first 2 be delayed?

This directory accompanies Sections 13 and 14 of the 17 December 2026 revision of [Paper 3](https://aixiv.online/abs/2612.01791). Index ternary digits from zero at the right. Let $m$ be the ternary length of $n>8$ and let $b(n)$ be the index of the first 2 in $2^n$, with value $+\infty$ when absent.

## Which exponents are covered?

If the lowest four trits are clean, $n$ is even. Select $a$ from the following table, write $n=a+3^r u$ with $r=v_3(n-a)$ and put $k=\ell_3(u)$. The [Lean proof](../../../formalization/Erdos406/ZeroCenters.lean) checks the exact residue list in both directions. The former table also listed 9 and 11. Both already have a 2 in the first four trits.

| $n$ modulo 27 | $a$ |
|---|---:|
| 0, 18 | 0 |
| 2, 20 | 2 |
| 8 | 8 |
| 26 | −1 |
| 15, 24 | −3 |

* **Stopping at 32 digits.** If $k\le32$, the search gives $b(n)\le\min(r+103,m+72)$ at every scale. The exponent $3^{86}\cdot521449968275774$ attains both bounds with $(k,m,b(n))=(31,117,189)$.
* **Comparing input and output.** Set $y=\lfloor 2^n/3^{r+1}\rfloor$ and consider its lowest $k$ trits. If one of these is 2 then $b(n)\le m+1$. Otherwise the upper bound $m+53$ holds if either signed difference $y-u$ or $2(y-u)$ has at most 11 nonzero balanced trits in its lowest $k$ places, or if a single map from output digits to input digits makes at most nine errors. At $n=8+3^{30}\cdot7332976262$ the two weights are 12 and 11, and the best map makes nine errors. The first 2 occurs at $104=51+53$.
* **Scope.** These bounds imply that any exponent surviving the first $4m$ trits must have $k\ge33$, two weights of at least 12 and at least ten errors for every map. An exponent with $m=30$ and $b(n)=98$ rules out the analogous $3m$ assertion. The $4m$ question and Erdős problem 406 remain open.

## Reproduce the searches

Use 64-bit Linux with Python 3.10 or later, GNU C++17 with OpenMP, and the GMP and GMP C++ development libraries. Keep assertions enabled. From the repository root run

~~~sh
sha256sum -c SHA256SUMS
python3 updates/2026-12-17/stopping/replay.py
OMP_NUM_THREADS=7 python3 updates/2026-12-17/stopping/replay.py --full
~~~

The default command compiles and exhausts the small lengths, verifies all reported witnesses by modular powering, checks sampled block identities and checks all entries of the new tables. The last command also recompiles and reruns the four large searches, comparing their output rows as multisets. It may take substantially longer. Set the thread count to suit the machine. Only the Python standard library is needed for these checks.

| Program | Archived output | Rows | What it checks |
|---|---|---:|---|
| [small.cpp](stops/small.cpp) | [small.txt](stops/small.txt) | 22 | All lengths 3 to 24 via lifting |
| [stop.cpp](stops/stop.cpp) | [results.txt](stops/results.txt) | 633 | Signed numerators, denominator 1 |
| [rational.cpp](stops/rational.cpp) | [fraction.txt](stops/fraction.txt) | 633 | Signed numerators with denominator 728, compiled with `-DDIVISOR=728` |
| [coupled.cpp](twist/coupled.cpp) | [rows.txt](twist/rows.txt) | 1,186 | Both signed differences |
| [recode.cpp](twist/recode.cpp) | [recode.txt](twist/recode.txt) | 5,337 | All nine maps |

The signed numerator rows give the center, scale, middle width, four stage counts, maximum relative position and its numerator, then maximum additive gap and its numerator. Here the additive gap subtracts the scale and **numerator length** from the position. It need not equal $b(n)-m$ for an ordinary integer lifting the fraction. Shared large-scale rows reuse the first four stage counts. [verify.py](stops/verify.py) reconstructs the totals over distinct jobs and checks both records in every row.

The paired rows give the center, scale, mode, budget, node and ending counts, then three pairs of a maximum and a witness. In order these concern clean prefix depth, relative first position and additive gap. A recoding mode is $3P(0)+P(1)$. The paired [verifier](twist/verify.py) checks all three records per row. The [table checks](tables.py) also use repeated balanced division for the example with $b(n)=104$.

## What was checked

On 17 December we ran the four complete traversals and the short-length calculation using GNU C++ 14.2.0, GMP 6.3.0 and seven OpenMP threads on x86-64 Linux. All rows matched. The paired searches visited 6,524,164,658 nodes and tested 2,281,197,994 possible endings, counting each test separately. The Python scripts checked 22,101 records. The checks of individual records verify attainment. Maximality rests on the traversals and coverage arguments in the paper.

[ZeroTail.lean](../../../formalization/Erdos406/ZeroTail.lean) uses modular squaring to check the exact first positions 189, 104 and 98. [ZeroCosts.lean](../../../formalization/Erdos406/ZeroCosts.lean) checks the 21-trit output block, the two weights and all nine recoding costs of the second example. The Lean reduction of a surviving exponent explicitly assumes the three finite search bounds. The enumerators run outside Lean. These are project replays and do not establish independent replication.
