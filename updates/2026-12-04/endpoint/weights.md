# A pointwise exclusion for sparse exponents

Call a power **clean** if its ordinary ternary expansion contains only 0 and 1. Number the trits from zero at the right. Balanced ternary uses the digits $-1,0,1$. In either notation the weight is the number of nonzero trits.

**Theorem from a finite calculation.** Suppose $n>8$ and $2^n$ is clean. Then $n=2s$ and all three conditions hold.

* The balanced weight of $n$ is at least **14**.
* The ordinary ternary weight of $s$ is at least **12**.
* The balanced weight of $s$ is at least **12**.

Thus any nonnegative $n$ expressible as the sum of at most 13 signed powers $\pm3^i$, with arbitrary nonnegative positions and repetitions, gives a ternary 2 unless $n=0,2,8$. Those three powers are $1,11,100111$ in ternary. The theorem also gives a position bound and allows arbitrary trits beyond a finite part of the exponent. The proof needs no prior search over an initial interval. It leaves open exponents with enough nonzero trits.

To see why repetitions are allowed, cancel opposite signs and carry from low to high. Three identical terms combine into a single term one place higher. Two identical terms combine into one opposite term here and one term of the original sign one place higher. The term count never increases. Once the original positions are exhausted, choosing the balanced remainder at each step reduces the absolute value of the remaining integer quotient until it reaches zero. This gives the unique balanced expansion.

There is also a restriction on how the ordinary trits $d_i$ of $s$ vary. Extend them by zeros on both sides and write
$$
 n=(3-1)s=\sum_{i\ge0}(d_{i-1}-d_i)3^i .
$$
The total variation $\sum_{i\ge0}|d_{i-1}-d_i|$ must be at least 14. Equivalently the count of maximal runs of nonzero trits plus the count of maximal runs of 2s must be at least seven. Each change contributes once for every threshold, 1 or 2, that it crosses. Each run crosses its threshold twice.

## Where the 2 occurs

Odd $n$ already have a units trit 2. For even $n>8$, test the first four trits. Put $g=-2$, so that $g^n=2^n$. Cubing shows
$$
 g^{3^b}\equiv1-3^{b+1}\pmod{3^{b+2}},\qquad b\ge0 .
$$
It follows that $g^n\bmod81$ depends only on $n\bmod27$. Direct enumeration gives exactly eight surviving residues. The table assigns an integer $a$ to each. Put $r=v_3(n-a)$, which is finite under the hypothesis $n>8$.

| $n\bmod27$ | $a$ | Minimum $r$ |
|---|---:|---:|
| 0, 9, 18 | 0 | 2 |
| 2, 11, 20 | 2 | 2 |
| 8 | 8 | 3 |
| 26 | $-1$ | 3 |
| 15, 24 | $-3$ | 2 |

Choose any one of the three columns below and read the entry $I$ in the appropriate row. Count nonzero digits **only at positions 0 through $r+I$** in the indicated representation of the indicated integer. If that count is at most the column budget, then **$2^n$ has a 2 by position $r+1+I$**. Higher exponent digits are arbitrary.

| $a$ | Balanced $n$, budget 12 | Ordinary $s$, budget 11 | Balanced $s$, budget 11 |
|---|---:|---:|---:|
| 0 | 102 | 109 | 88 |
| 2 | 89 | 90 | 81 |
| 8 | 85 | 74 | 79 |
| $-1$ | 104 | 73 | 70 |
| $-3$ | 90 | 78 | 82 |

In particular, a single uniform test can use positions 0 through $r+109$ and guarantee a 2 by $r+110$ whenever any one of the three budgets holds. This gives the stated global result. In particular the balanced weight of $n$ exceeds 12 and has the parity of $n$, since each nonzero term is odd.

## Why subtracting the reference leaves the digit count exact

For the first column write $n=a+3^rt$. Since $2|a|<3^r$, $a$ is exactly the bottom $r$ balanced trits. The higher trits are those of $t$, starting with a nonzero trit. In table order the bottom trits cost $0,2,2,1,1$. Deduct this cost from 12 to obtain the number of nonzero trits allowed in the inspected part of $t$.

For the other two columns set $e=1$ when $a<0$ and $e=0$ otherwise. Write
$$
 h=(a+e3^r)/2,\qquad s=h+3^rv,\qquad t=e+2v .
$$
Here $h$ has only trits 0 and 1 and $0\le h<3^r/2$. In both ordinary and balanced ternary it therefore gives the exact bottom $r$ trits of $s$. Their weights in table order are $0,1,2,r,r-1$. Deduct this cost from 11. A negative remainder already makes the hypothesis impossible. The first trit $d$ of $v$ must satisfy $e+2d\not\equiv0\bmod3$ because the valuation is exact.

## Exhausting a fixed valuation

The verifiers read the higher exponent trits from low to high. Relative index $i$ means input position $r+i$ and output position $r+1+i$. At a node, set undetermined trits to zero and keep the resulting power modulo $3^{r+1+125}$. Negative powers use modular inverses. For the first column this power is $g^{a+3^r t}$ for the current partial $t$. For the other columns it is $4^{h+3^rv}$ for the current partial $v$.

Appending trit $d$ at relative index $i$ changes the output trit there by $-d\bmod3$ for the first column, or $+d\bmod3$ for the other two. Indeed the multiplier is $g^{d3^{r+i}}$ or $g^{2d3^{r+i}}$, and the old residue is 1 modulo 3. The cubing congruence proves both rules. All lower output trits stay fixed, so any trit 2 closes that branch permanently.

The programs check the bottom $r+1$ output trits and try every allowed next trit consistent with the remaining budget and the first-trit restriction. They multiply by the appropriate exact modular power for each surviving nonzero choice. Zero choices continue in the same loop. With the budget exhausted they still read zeros until failure. Reaching relative index 125 on a live branch raises an error. In particular an unbounded gap before the next nonzero trit cannot escape the search.

In the first column the program skips recording failures of nonzero choices. This does not lower the maximum. At index zero at least one of the two nonzero choices survives. At any later index a rejected nonzero choice implies that zero survives. That surviving branch fails strictly later in a completed search.

For each tested valuation the program verifies a word attaining its maximum by direct modular powering. A row maximum bounds the entire search under the local budget through that index. Indeed any proposed low part with that budget can be extended by zeros for purposes of the search. Actual higher trits cannot change the resulting witness. Conversely the logged attaining word can be extended to make the exponent positive and even without changing the inspected trits. For $n$ add a suitable multiple of $3^{r+I+1}$, which is odd. For $s$ add a sufficiently large multiple of the same modulus. This gives sharp bounds for the local tests, where the higher trits are free.

## Reducing the infinitely many valuations

Let $q=3^{r+1}$, $y=g^a$ and $c_r=(y-[y]_q)/q$, where brackets denote least residue modulo $q$. Fractions with denominators prime to three use modular inversion. Define $U_r=(g^{3^r}-1)/q$. Cubing gives
$$
 U_{r+1}=U_r+qU_r^2+(q^2/3)U_r^3 .
$$
Thus $U_r$ stabilizes modulo $q$ from this index onward. Write $U$ for the compatible limit. Expanding $(1+qU_r)^t$ modulo $q^2$ gives, even for negative integer $t$,
$$
 \frac{g^{a+3^rt}-[y]_q}{q}\equiv c_r+yUt\pmod q.
$$
This determines relative output trits 0 through $r$, inclusive.

For $r\ge5$, the three nonnegative references have $c_r=0$. For $a=-1$, the fraction $-1/2$ has every trit 1 and $c_r=-1/2$. For $a=-3$, the fraction $-1/8$ has alternating trits 1 and 0 from the units place, by the geometric series. Its remaining tail is $-1/8$ or $-3/8$ according to parity.

In the first column the program tests $r=125,126$. If their maxima are $D_1,D_2<125$, every $r\ge\max(5,D_1,D_2)$ is covered through the required final trit by the test of matching parity. Every smaller admissible valuation is tested directly.

For the two columns involving $s$, negative references already require $r\le11$ or $r\le12$ by the bottom cost. All these cases are tested directly. For nonnegative references the same stabilization applies with $t=2v$ and no parity dependence. The program tests $r=125$, obtaining maximum $D$, and directly checks every smaller admissible $r<\max(5,D)$.

The following are the large-valuation maxima from the calculation. In the first column both parities gave the displayed value. A dash means the bottom cost bounds the valuation.

| $a$ | Balanced $n$ | Ordinary $s$ | Balanced $s$ |
|---|---:|---:|---:|
| 0 | 96 | 100 | 78 |
| 2 | 69 | 67 | 77 |
| 8 | 79 | 57 | 56 |
| $-1$ | 83 | — | — |
| $-3$ | 75 | — | — |

## Two examples

Take $s=3^{59}\cdot646515819865470783414411870449372722712626$. Its ordinary ternary expansion has exactly eleven nonzero trits. The first 2 of $4^s$ is at position $169=59+1+109$. This attains the ordinary bound at $a=0$.

For an example with no upper limit on the position, take
$$
 s=3^r\cdot50063119636421703226584702732587881,\qquad r\ge100.
$$
Again $s$ has exactly eleven nonzero trits. The first 2 of $4^s$ is at **exactly $r+101$**. The check below proves the assertion at $r=100$. For every larger $r$, the bottom $r+1$ trits represent 1 and the next 101 are unchanged by the stabilization formula. In either example, if the first 2 is at $b$, adding any nonnegative multiple of $3^b$ to $s$ preserves that first occurrence.

```python
for s, b in [
    (3**59 * 646515819865470783414411870449372722712626, 169),
    (3**100 * 50063119636421703226584702732587881, 201),
]:
    v, weight = s, 0
    while v:
        v, d = divmod(v, 3)
        weight += d != 0
    assert weight == 11
    x = pow(4, s, 3**(b + 1))
    assert [i for i in range(b + 1) if x // 3**i % 3 == 2] == [b]
```

## Replay

Use Python 3.10 or later with its standard library. Run these commands in the directory containing both programs. The explicit options select the bounds proved here.

```sh
python -B signed.py --strong
python -B ordinary.py --bound 11
python -B ordinary.py --bound 11 --balanced
```

Compare the outputs with **strong.log**, **ordinary11.log** and **balanced11.log**, respectively. Each line gives a reference, the large-valuation test result if applicable, row and visit counts, the latest relative index, and an attaining valuation and word. The logged variable `v` stands for $t$ in the first program and $v$ in the second. Visits count recursive calls, with successive zeros processed inside a call. Add `--anchor 0` or another reference to replay one row. The complete calculation can take several minutes.

As a separate check, each of the fifteen logged maxima was lifted to a positive even exponent as described above and its first 2 was verified by direct modular powering. This checks the witnesses only. The exhaustive search has no formal proof assistant verification.
