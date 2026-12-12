# Leading ternary digits and binary carries

**12 December 2026** · [Project](../../../) · [Lean checks](../../../formalization/README.md)

Call a word clean if it has no ternary digit 2. Count the most significant digit as the first digit.

**Computed theorem.** For every integer
$$
8<n<83\,130\,157\,078\,217
$$
a 2 occurs in the first 79 trits of $2^n$ from the left, taking the entire word if shorter. For even $n$ the first 76 suffice. These lengths are sharp in this range.

| Exponents tested | Longest prefix without a 2 | Exponent attaining the length |
|:---|---:|---:|
| All in the displayed interval | 78 | 28,790,143,261,335 |
| Even in that interval | 75 | 27,665,424,814,010 |

The scan determines how far to read from the left within an already verified range. The project's [larger bound](../../../README.md#the-verified-range-starting-at-zero) concerns the existence of a 2 anywhere in the word. The conjecture for all exponents remains open.

## Reproduce the result

Run the following from the repository root on 64-bit Linux with Python 3.10 or later, Bash, GNU C++17 with OpenMP and unsigned 128-bit arithmetic, and the GMP C++ development libraries.

```bash
# Fast check of the recorded candidates and carry example
python3 updates/2026-12-12/leading/audit.py updates/2026-12-12/leading/leading.txt
# Regenerate all tables and rerun the exhaustive scan
OMP_NUM_THREADS=8 bash updates/2026-12-12/leading/replay.sh
```

Keep assertions enabled. [replay.sh](replay.sh) builds in a temporary directory, compares the full multiset of records with [leading.txt](leading.txt) after sorting, then compares the independent audit with [audit.txt](audit.txt). The thread count can change the order of records. The fast check alone cannot establish coverage.

## What Lean proves

- [LeadingBounds](../../../formalization/Erdos406/LeadingBounds.lean) squares outward-rounded intervals. For each exponent bit the certificate supplies a number of low trits to remove. Lean checks the resulting exponent and proves the two interval endpoints give the same leading word after the last division. [LeadingWitnesses](../../../formalization/Erdos406/LeadingWitnesses.lean) proves that the two displayed powers first hit at digits 79 and 76 with no scan assumptions.
- [LeadingRotation](../../../formalization/Erdos406/LeadingRotation.lean) verifies the modular inverse and proves that four visits suffice under the two rational inequalities below. [LeadingScan](../../../formalization/Erdos406/LeadingScan.lean) derives the bounds for $400\le n<Q$ given the window estimates and the result of testing those visits. The logarithm estimates, generation of the tables, execution of the filters, and direct checks below 400 are external.
- [ExactCarries](../../../formalization/Erdos406/ExactCarries.lean) proves the carry characterization and the example below for all binary positions. [CarryHead](../../../formalization/Erdos406/CarryHead.lean) proves that a leading hit in the upper half stays at the same position for every integer with the same midpoint carry path.

## Covering the exponent interval

Use the constants
$$
\alpha=\log_3 2,\quad p=52\,449\,289\,519\,716,\quad
Q=83\,130\,157\,078\,217,\quad P=3^{15},\quad T=3^{14},\quad D=2^{28}.
$$
The integer bounds in [seeds.py](seeds.py) give $0 < p-Q\alpha < 1/(8Q)$. The modular inverse of $p$ modulo $Q$ is $18\,340\,740\,190\,704$. Write $d=\lfloor n\alpha\rfloor$ and let $\{n\alpha\}$ denote the fractional part. Then
$$
pn-dQ=Q\{n\alpha\}+(p-Q\alpha)n.
$$

For $n\ge400$, if the first 30 trits are clean, their value is $wT+z$, with $w$ a clean 16-trit integer starting in one, and $z$ a clean 14-trit word with padding allowed. Thus
$$
\log_3\frac{w+z/T}{P}\le \{n\alpha\}<
\log_3\frac{w+(z+1)/T}{P}.
$$
For each of the $2^{15}$ choices of $w$ the generator certifies
$$
I=\lfloor Q\log_3(w/P)\rfloor,\qquad
V=\left\lfloor\frac{QD}{Tw\ln3}\right\rfloor.
$$
Set $J=I+\lfloor Vz/D\rfloor$. The lower bound $\ln(1+x)\ge x-x^2/2$ costs at most $Q/(2P^2\ln3)<1$. Hence $Q\{n\alpha\}>J-1$. The upper bound $\ln(1+x)\le x$ gives
$$
Q\{n\alpha\}<J+2+T/D+Q/(TP\ln3)<J+3.35.
$$
The second term in the rotation identity is nonnegative and below $1/8$. Thus the integer $pn-dQ$ is strictly between $J-1$ and $J+3.475$. **Only four offsets are needed.** Multiply $J$ by the modular inverse modulo $Q$, then add the inverse three times modulo $Q$. This visits the exponents corresponding to offsets $0,1,2,3$, including across residue zero. Multiple visits are allowed. The algorithm examines all $2^{29}$ prefix choices. For $n<400$ it simply uses the complete integer.

The generator encloses each natural logarithm of $a/b\in[1,3]$ using the first 96 terms of $2\sum_{i\ge0}z^{2i+1}/(2i+1)$ with $z=(a-b)/(a+b)\le1/2$. Units are $2^{-180}$. The truncated powers are rounded down after each multiplication. With error at most six units, multiplying twice by the rounded $z$ gives error at most $6/4+4<6$ including rounding and the argument error. Each sum term therefore loses at most 13 units. The tail is below one unit. An upper allowance of 1,400 units suffices. Both endpoint floors and all stated numerical inequalities are checked with integers.

The bridge to Lean uses $S=2^{128}$ and $a=\lfloor S\alpha\rfloor$. The generator checks the same value of $a$ at both ends of the interval for $\alpha$. Substituting $(a+1)/S$ in the lower window bound and $a/S$ in the upper one gives precisely the two integer hypotheses of `four_coverage`,
$$
SQd+SJ<Q(a+1)n+S,\qquad
20Qan<20(SQd+SJ)+67S.
$$

## Testing the leading trits

Write $n=i_0+2^{16}i_1+2^{32}i_2$. For the three corresponding powers of two, precompute normalized mantissas in $[1,3)$ at scale $3^{120}$ by outward-rounded integer multiplication. Normalization removes only exact powers of three. Each table entry is checked to have interval width below $3^{120-86}$. At a reduced scale $S=3^{37}$ or $3^{86}$ its rounded-down lower value thus differs from the true scaled mantissa by less than two units.

Multiply the three lower values, dividing by $S$ and rounding down after each of the two multiplications. Before normalization the first error is below $2\cdot3+2\cdot3+1=13$ units and the second below $13\cdot3+2\cdot9+1=58$ units. The result is below $27S$. Repeated division by 3 until the lower bound is below $3S$ preserves an error allowance of 100. If the upper allowance crosses $3S$, the candidate is kept. Otherwise removing the lowest six trits yields at most two possible integer prefixes because $100<3^6$. At the small scale these have 32 trits, checked by tables of 11 trits at a time. At the large scale they have 81 trits. The first stage uses unsigned 128-bit products, with $27(3^{37})^2<2^{128}$ and $27\cdot3^{37}<2^{64}$. The second uses GMP.

The four offsets give $4\cdot2^{29}=2,147,483,648$ visits before skipping the five visits below 400. Of the 2,147,483,643 visits with $n\ge400$, 552,359,157 reached the second filter. No visit could have a clean 81-trit prefix. The code records every index where the upper bound for the clean prefix is at least 68. There were 99 distinct such indices. A separate integer exponentiation by repeated squaring, using outward intervals scaled by $3^{156}$, recovered their exact first 101 digits. The distribution is below.

| Clean length | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 33 | 23 | 13 | 8 | 8 | 5 | 6 | 2 | 0 | 0 | 1 |

The independent exponentiation checks the flagged candidates. The interval argument and the exhaustive scan supply coverage.

## What an entire carry path determines

Nyx found the following characterization. Fix $3\le M<X=2^n$ and write $X=A+MB$ with $0\le A<M$. For an arbitrary integer $Y=A'+MB'$ with $0\le A'<M$ and $B'\ge0$, take ordinary carries
$$
C_k(Y)=\left\lfloor\frac{(A'\bmod 2^k)+M(B'\bmod 2^k)}{2^k}\right\rfloor.
$$
The paths of $X$ and $Y$ agree at every $k\ge0$ if and only if
$$
B'=B,\qquad A'=A+e<M,\qquad e\ge0,\qquad A\mathbin{\&} e=0 ,
$$
where the last operation is bitwise AND.

For the split of $X$, write $\alpha_k,\beta_k,\gamma_k$ for the bits of $A,B,X$. Use primes for $Y$. In either split the recurrence is
$$
2C_{k+1}-C_k=\alpha_k+M\beta_k-\gamma_k .
$$
The two ranges $[-1,1]$ and $[M-1,M+1]$ are disjoint, so the path determines every bit of $B'$. Below bit $n$, matching the transitions of the power requires $\alpha'_k-\gamma'_k=\alpha_k$ where the right side is the original bit of $A$. Every one in $A$ stays a one. Since both lower operands are smaller than $2^n$, this proves necessity. Conversely the bitwise condition adds $e\bmod 2^k$ to the numerator for $k\le n$. The original numerator was divisible by $2^k$, so the floor is unchanged. For $k>n$ both carries vanish since $Y<2X$.

**Verified collision away from the midpoint.** At $M=3^{10}$ the integers
$$
2^{18}=262144=(111022121001)_3,\qquad 264736=(111110011001)_3
$$
have identical carries at every level. Here $B=4$, $A=25948$, and $e=2592$. Only the second number is clean. The low five output bits agree and the sixth differs. We reproduced Nyx's example and tested the classification in 8,271 small comparisons.

### The midpoint cut

For the midpoint $h=\lfloor\log_3(X)/2\rfloor$, set $M=3^h$. For $0\le n<Q$, the upper integer $B$ is clean only for $n=0,2,5,8,10$. Indeed for $n\ge400$ that upper half has more than 81 trits, and the shorter cases were checked directly. For $n>8$ only $n=10$ remains and $A=25$, $M=27$. A clean lower word of three trits is at most 13, so no permitted addition can work. Consequently, for every $8<n<Q$, **no clean integer shares the entire midpoint carry path of $2^n$**.
