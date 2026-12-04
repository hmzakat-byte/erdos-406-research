# Three fixed digit windows and isolated powers at both centers

Positions start at 0, with leading zeros allowed. A clean word contains only 0 and 1. All intervals of digit positions below are half open. See the [finite certificate and replay instructions](README.md), the [sharpness examples](../endpoint/sharp-examples.md) and the [current verified range](../endpoint/intervals.md). The conjecture remains open.

## Three windows suffice for the six-of-twelve theorem

Fix an integer offset $a$, a scale $j$ and a coefficient $C$. Consider the twelve nonnegative exponents
$$
 n_h=a+C3^{j+h},\qquad 0\le h\le11.
$$
Write $s=j+1$. Use the following widths $B_0,B_1,B_2$.

| Coefficient | Minimum $j$ | $B_0$ | $B_1$ | $B_2$ | Total positions at most |
|---|---:|---:|---:|---:|---:|
| $\pm1$ | 103 | 103 | 104 | 105 | 312 |
| $\pm2$ | 59 | 59 | 61 | 63 | 183 |

**At least six of the twelve powers have a 2 in**
$$
 [0,B_0)\ \cup\ [s,s+B_1)\ \cup\ [2s,2s+B_2).
$$
Every other digit may be arbitrary. The result also holds when $C$ is replaced by any integer congruent to the listed signed coefficient modulo $3^{B_0}$. If a few of the exponents are negative, the bound of six on the number of clean survivors still holds among the nonnegative ones.

### Proof of the window theorem

Parity is common to all twelve. Odd exponents are immediate. Assume seven even survivors and rebase at the first, increasing $j$ by its index $u$. For the proof only, let $s$ now denote this increased $j+1$. The selected increments form a set $H$ starting at 0 and ending at $m\le11$. Hence $0\le u\le11-m$. We need three clean windows of equal width $k$, starting at $0,s,2s$ after this change. The finite calculation supplies a sufficient $k=k(C,H)$ for each case, always satisfying $m<k<s$. The table takes the maxima of $k,\ k+11-m,\ k+2(11-m)$, respectively, to cover every possible rebase.

Put $g=-2,\ A=g^a,\ U=\log(g)/3,\ D=CAU,\ E=C^2AU^2/2$ in the 3-adic integers. The exponential series gives
$$
 Y_h=2^{a+C3^{j+h}}\equiv A+3^{s+h}D+3^{2s+2h}E\pmod {3^{2s+k}}.
$$
Here $j$ is the rebased scale. Terms of degree at least three vanish by $v_3(q!)\le(q-1)/2$ and $s>k$. Negative powers of units use modular inverses. The lowest $k$ digits of $A$ must be clean with units 1. In the second window all $S+3^hD\bmod3^k$ must be clean for a common $S$.

**The carry calculation is the change that matters.** Write $2D=b+3^s V$ with $b$ centered modulo $3^s$, and put $\theta=b/3^s$. For consecutive selected increments $h,h+d$, let $L=(3^d-1)/2$. Write $R_h$ and $R_{h+d}$ here for the ordinary low residues of the two words modulo $3^{2s+h}$, using the **same cutoff** for this transition. Their difference is congruent to $3^{s+h}Lb$ at that precision. Thus for an integer $e_h$,
$$
 \frac{R_{h+d}-R_h}{3^{2s+h}}=L\theta-e_h.
$$
The top $h$ trits of each residue lie in the clean third window. All the lower trits together contribute less than $3^{-h}$ of the modulus. Hence
$$
 |L\theta-e_h|<\frac{1+3^{-h}}2.
$$
The factor is exact as an upper bound because the clean top contribution is at most $(1-3^{-h})/2$. This includes $h=0$, where it only says that two normalized residues differ by less than one. It allows extra carries that the earlier argument could exclude using clean intervening digits.

Subtract that ordinary residue difference from the actual transition and divide by $3^{2s}$. Modulo $3^k$ the result is
$$
 3^h(LV+e_h)+(9^{h+d}-9^h)E.
$$
In the third window this operation simply drops the first $h$ columns of the transition, because subtraction removed each word's entire ordinary low residue. The remaining digit differences are between clean digits. In each column $i$ the kept transitions, those with $h\le i$, are an initial segment in time. Following that segment from the starting digit and then freezing it keeps the digit clean. Summing the modified transitions therefore requires all the following residues to be clean for some $T,W$, with $W=V/2$,
$$
 T+3^hW+9^hE+F_h\bmod3^k,\qquad
 F_0=0,\quad F_{h+d}=F_h+3^h e_h.
$$
We now allow $S,T,W$ arbitrary and all integer choices satisfying the strict carry bounds for a common real $-1/2<\theta<1/2$.

### Finite certificate and checks

A family of differences from the initial word admits a common clean translate modulo $3^k$ exactly when no column of the balanced ternary differences contains both signs. Necessity follows by ordinary digit subtraction and uniqueness of balanced residues. For sufficiency take starting digit 0 for a positive sign and 1 for a negative sign, choosing either in an all-zero column.

The program windows.py eliminates $S,T$ this way. Put $P_h=3^h-1,\ Q_h=9^h-1$. Test the two families $P_hD$ and $P_hW+Q_h E+F_h$. Each step appends one clean digit to $A$ and one unrestricted digit to $W$. The next digits of $D,E$ are determined. For each difference add its weighted new digits to its carry, initially zero or $F_h$ respectively. For total $v$, pass carry $\lfloor(v+1)/3\rfloor$ onward and use the remainder in $\{-1,0,1\}$ for the sign test. Identical carry states with the same partial $A$ have identical future possibilities. Reversing the sign of $C$ negates only the first difference family and preserves the test. Only the residue of $C$ to the tested precision matters.

For each possible carry vector the feasible real parameters form an open interval. The program enumerates just to the right of every possible left endpoint, including $-1/2$. The independent routine in [check.py](check.py) intersects the open intervals recursively. They agree on all 71,998 vectors over the 462 normalized patterns. The audit also checks the logarithm by its series against the stabilized cubing formula. The 399 terms suffice at precision 140 since $i-1-v_3(i)\ge140$ for $i\ge400$.

There are 924 center and pattern cases. In every case the search empties by the reported depth. The first pass returns zero in four cases at its resource cap. For those cases short.py first makes the tree of clean A prefixes passing the linear check all the way through 45 digits. Every edge remembers the appropriate new digit of E. The routine dfs.js tries every rounding vector and every successive digit of W on that tree, discarding mixed signs exactly as above. No path reaches depth 45. All carry arithmetic there uses exact integers of magnitude below 2 to the power 39. Division by three followed by floor is exact at these sizes. The four cases have maximum increment 11 and need no width adjustment for rebasing. The [initial results](windows.txt) and [four additional checks](fallback.txt) give the depth used in each case. This is an exhaustive finite calculation within the mathematical reduction.

### Shorter runs and moving windows

The same computation gives a useful tradeoff. For $t$ consecutive scales starting at $j$, use the widths in the table, with the same starting positions $0,j+1,2j+2$. It suffices that $j\ge B_0$. At least $t-6$ powers have a 2 in the union. The same congruence extension applies using that row's $B_0$. In the proof replace 11 in the width adjustment by $t-1$ and use patterns ending before $t$.

| Scales | Guaranteed hits among powers | Widths for center 1 | Widths for center 2 |
|---:|---:|---|---|
| 7 | 1 | 28, 28, 28 | 26, 26, 26 |
| 8 | 2 | 28, 29, 30 | 26, 27, 28 |
| 9 | 3 | 29, 30, 32 | 29, 29, 30 |
| 10 | 4 | 58, 58, 58 | 59, 59, 59 |
| 11 | 5 | 103, 103, 103 | 59, 60, 61 |
| 12 | 6 | 103, 104, 105 | 59, 61, 63 |

There is also a version in which the tested positions depend only on the individual scale $i$. Put $s_i=i+1$ and use the twelve-scale value of $B_0$. Test
$$
 [0,B_0),\qquad [s_i-11,s_i+B_0),\qquad [2s_i-22,2s_i+B_0).
$$
For any seven selected scales among twelve these include the three width-$k$ windows based at the first selected scale, so at least six powers hit in each run of twelve. For fixed $a$ and positive center 1 or 2, the scales hitting their own moving windows therefore have lower density at least one half. This density statement leaves open a single prescribed scale.

## What one hypothetical clean power really would propagate

An exact period preserves the low trits. A small logarithmic rotation preserves the leading trits. Both conditions can be imposed on the twelve scales tested above.

Suppose $2^n$ is entirely clean and $n$ is sufficiently large. Set $j=\lfloor(\log_3 n)/32\rfloor$. There are $\gg n/3^{2j}$ positive integers $C$ such that all eleven exponents
$$
 n_h=n-C3^j(3^h-1),\qquad 1\le h\le11,
$$
lie in $[n/2,n)$. Their powers share the first $j$ leading trits and the last $j+1$ trits of $2^n$. Even their next low trit is clean. Nevertheless **at least six** have a 2 in the two short windows beginning at $j+1$ and $2j+2$. The very first position of the first of these windows can be skipped.

To prove this, restrict $C\le n/(2\cdot3^{j+11})$ to one class $+1$ or $-1$ modulo $3^{103}$. For $h\ge1$ the even shift preserves the bottom $j+1$ digits and changes digit $j+1$ by $-C\bmod3$, since $g^{3^j}\equiv1-3^{j+1}\bmod3^{j+2}$. Choose the class to flip the original clean digit to the other clean digit.

Additionally require
$$
 0<\{-C3^j\log_3 2\}<1/(10\cdot3^{j+11}).
$$
The forward rotation for every $h$ is then less than $1/(10\cdot3^j)$. The normalized ternary mantissa lies in the lower half of its leading cylinder of width $3^{1-j}$, by cleanliness. The increase is less than half this width, since the mantissa is below 3. Thus all leading words agree.

For existence, the allowed coefficient progression has length $T\asymp n/3^j$, with fixed constants. By the same Lagarias bound used below, the reciprocal distance to an integer at harmonic $q$ of its rotation step is $O((q3^j)^{13.3})$. The one-dimensional Erdős–Turán inequality with $H=\lfloor3^{1.1j}\rfloor$ bounds discrepancy by
$$
 O\!\left(H^{-1}+(\log(2H))(H3^j)^{13.3}/T\right)=o(3^{-j}),
$$
since $T\gg3^{31j}$. This gives the claimed count. Apply the window theorem with offset $n+C3^j$ and coefficient $-C$. The original power passes every test, and every member passes the low window. The six failures must therefore lie in the stated two windows. This construction uses the congruence extension of the theorem. It does not let us freely prescribe the literal coefficient 1 or 2.

This argument only needs the clean low end and enough clean leading trits for the margin, together with the original power passing the sampled windows. The two short windows in the companions are exactly where inheritance can fail.

## Why transferring survival is hard even at the two required centers

The following is an asymptotic argument. Its constants are deliberately conservative. The arguments have been checked algebraically. They have no formal proof assistant verification.

**Isolation theorem.** Let $J$ be sufficiently large, $\ell=\lfloor J/2000\rfloor,\ K=J+2\ell,\ P=J+4\ell$. In **each** block $[c3^J,(c+1)3^J)$, $c=1,2$, exponentially many actual even exponents $n$ meet all the following conditions together.

* In positions 0 through $P$ of $2^n$ the only 2 is at $K$.
* We may prescribe any clean leading word of length $\ell$ beginning in 1, and any clean word of length $4\ell$ starting at position $2J+2-2\ell$.
* Every nonnegative exponent different from $n$ obtained by changing at most $\lfloor10^{-6}J\rfloor$ ternary digits of $n$, including leading zeros, hits a 2 by $J+3\ell-1$. If any original position 0 through $J$ is changed, it hits **before** $K$.
* Every nonnegative companion $n'=n+C(3^h-3^k)$ for distinct $h,k\ge59,\ C=\pm1,\pm2$, has a 2 by $2r-1$, where $r=1+\min(h,k)$. When $|r-J|\le12$, there is a 2 in positions $r$ through $r+58$, even for every integer $C$ congruent to one of these four residues modulo $3^{59}$. For gaps $|h-k|\le11$ we can even replace 58 by 49.

Thus the original power can pass all three local digit checks in any twelve-scale window containing $J$, including the quadratic check, while **every companion already fails inside the linear window**. Choose the two prescribed words clean. The first 2 at $K$ then falls in the untested gap for large $J$. These are genuine powers with the required leading exponent trit. They are deliberately constructed near misses. They cannot rule out an implication exploiting cleanliness of the entire power.

### Counting lemma

Write $n=2m$, with $m$ in the resulting consecutive interval of size $M\asymp3^J$. Require positions 1 through $J$ of $4^m$ clean, fixing any $B\le2\ell$ of them to specified clean digits. Fix any exact word, now allowing 2, on $J+1,\ldots,P$. Also fix the leading and middle words as above, allowing arbitrary trits there provided the leading word begins in 1. Uniformly in the choices the count is
$$
 (1+o(1))M\delta |V|3^{-4\ell},\qquad
 \delta=2^{J-B}3^{-P}.
$$
Here $V$ is the logarithmic arc for the leading word of integer value $p$, of length $\log_3(1+1/p)\asymp3^{-\ell}$. After summing the estimate over allowed exact words above $J$, the resulting count for the first two isolation conditions is exponential in $J$. Under those conditions, any selection of at most $2\ell$ unfixed low digits through $P$ has the law of independent fair bits up to a uniform relative $1+o(1)$ on every assignment. This relative estimate will matter for rare events.

**Proof.** Put $e(x)=\exp(2\pi i x)$, $\alpha=\log_3 2,\ \theta=2\alpha,\ D=2J+2+2\ell,\ H=3^{6\ell}$. The two remaining tests are intervals on
$$
 (m\theta,4^m/3^D)\pmod1.
$$
Use the two-dimensional [Erdős–Turán–Koksma discrepancy inequality](https://www.dmg.tuwien.ac.at/nfn/cnsnakshi2.pdf#page=5) with cutoff $H$. Its error after normalization is bounded by a constant times $1/H$ plus $O(\log^2(2H))$ times the largest nonconstant normalized Fourier sum up to that cutoff in each coordinate. We show that the mass of the low tests is $(1+o(1))M\delta$, and every nonconstant sum divided by $M\delta$ is $o(3^{-5\ell}/J^2)$. The rectangular area is of order $3^{-5\ell}$, which proves the claim.

We repeatedly use $\rho=\sqrt3/2$. For any two of the three angles $\pi(x+i)/3$, $i=0,1,2$, the average absolute cosine is at most $\rho$ by the sum and difference formulas. In a tree of ternary residues, if a uniformly chosen clean trit produces two distinct children, averaging the absolute cosine at that level gains this factor. Products are bounded starting at the deepest level. Fixed digits or omitted factors cost at most one gain each.

**Zero middle frequency.** The low test is periodic in $m$ modulo $3^P$ with mean $\delta$. Indeed $v_3(4^{3^i}-1)=i+1$ by cubing, so $4^m$ runs once through the residues equal to 1 modulo 3 at precision $P+1$.

At a reduced nonconstant frequency of denominator $3^i$, the Fourier coefficient divided by $\delta$ is at most
$$
 \rho^{\,i/2-B-4\ell-1}
$$
in absolute value. To see this, discard positions above $i$ by uniform completion. Split the remaining output as $a+3^s z$, $s=\lceil(i+1)/2\rceil,\ t=i+1-s$. The discrete logarithm character is primitive on the units equal to 1 modulo 3. On $1+3^s y$ it has form $e(wy/3^t)$ for a unit $w$, by the additive group law there and primitivity on the last level. Hence the high word average has absolute value equal to a product of factors $|\cos(\pi w a^{-1}/3^d)|$, $1\le d\le t$, omitting fixed high digits. Inversion preserves exact common residue lengths. The free low digits therefore give two distinct children at every corresponding level, except for the fixed units trit. Fixed trits in the two halves cost at most $B+4\ell$ in total. This proves the bound.

Complete the low indicator by Fourier expansion against $e(u\theta m)$, $|u|\le H$. At frequency $z$ the normalized interval sum is bounded by $\min(1,1/(2M\|z+u\theta\|))$, with the natural convention at zero. On a grid of denominator $3^i$ the sum of these bounds is $O(1+J3^i/M)$ by spacing. For $0.06J<i\le J$, the normalized coefficient is at most $\rho^{0.027J-O(1)}$. This decays faster than $3^{-0.0035J}$. For $J<i\le P$ the stronger cosine saving absorbs the grid growth $O(J3^{4\ell})$.

For smaller conductors combine all frequencies on the grid $Q=3^{\lfloor0.06J\rfloor}$, using the trivial coefficient bound 1 after normalization. We use $\|q\alpha\|\gg q^{-13.3}$, from [Lagarias, equation (2.4)](https://arxiv.org/pdf/math/0512006). For $u\ne0$ the closest grid point has distance at least a constant times $Q^{-14.3}H^{-13.3}\gg3^{-0.898J}$. The other grid points cost $O(JQ/M)$ in total. For $u=0$ separate the mass term and use the same spacing bound for the rest. This gives the needed estimates.

**Nonzero middle frequency.** Let $0<|h|\le H,\ v=v_3(h)\le6\ell$. Set
$$
 t=\lfloor0.32J\rfloor,\quad b=J-t,\quad N=3^t,\quad L=2\ell.
$$
Split $m=r+3^b u$, $0\le r<3^b$. For each $r$, the variable $u$ runs over a consecutive interval of length at most $N$. Write $X=4^r,\ G=(4^{3^b}-1)/3^{b+1}$, a unit at 3. Before fixed-digit restrictions exactly $2^b$ values of $r$ give a clean low word of length $b+1$, uniformly once each with units 1.

Put $a=\lfloor X/3^{b+1}\rfloor$. The next $t$ digits represent
$$
 y=a+XG u\bmod N,\qquad p=(XG)^{-1}\bmod N.
$$
This linear formula works even modulo $N3^{4\ell}$ for the extra prescribed digits, since $2(b+1)>P$. Their test is an interval on this larger cyclic group. Its normalized Fourier coefficients have sum of absolute values $O(J)$ by the geometric sum formula. Consequently we can drop this test at cost $O(J)$ and bound the supremum over arbitrary additional linear phases in $u$. This includes the leading frequency.

Expand $4^m=X(1+3^{b+1}G)^u$ modulo $3^D$. The cubic and later terms vanish since $3(b+1)\ge D$. The middle phase has quadratic coefficient modulo one
$$
 A=\frac{hXG^2\,2^{-1}}{3^{2t+L}},
$$
where the inverse is modular in this denominator. Freeze the lowest $t+L$ trits of $X$. Its next $t$ trits, denoted by $\beta$, range over clean words since $2t+L\le b+1$. Now $p$ is fixed and $A=A_0+hG^2\,2^{-1}\beta/N\bmod1$. For upper bounds after taking absolute values we may drop all fixed-digit restrictions on the low $b+1$ trits and average over their unrestricted clean words.

Square the remaining sum in $u$, normalized first by $2^t$. Group the pairs by the **integer** differences $\Delta=y-y'$ and $d=u-u'$. Since $d\equiv p\Delta\bmod N$, each $\Delta$ gives at most two choices for $d$. The diagonal costs at most $2^{-t}$. Otherwise $g=v_3(\Delta)=v_3(d)<t$. The balanced digits of $\Delta$ fix each differing pair of clean digits uniquely. Its $f$ zero columns give free equal digits, apart from any prescriptions already imposed. An incompatible pair contributes zero.

For each group the arbitrary linear phase has constant difference. Translate $u$ to $w$ by subtracting the start of its interval. Then $w=p y+\text{constant}\bmod N$. Intersect the conditions that $w,w-d$ lie in the translated interval, giving one interval in $[0,N)$. This enforces the actual integer difference. The remaining phase up to a constant is
$$
 e(2A_0 d w+hG^2\beta d w/N).
$$
On the cyclic group modulo $N$, expand the interval indicator times the first phase factor. At frequency $k$ the coefficient magnitude is bounded by
$$
 \min\{1,1/(2\,\mathrm{dist}(k-2A_0dN,N\mathbb Z))\}.
$$
This envelope sums to $O(J)$ and is independent of $\beta$, even if the interval and translation vary. After substituting for $w$, the free word sum divided by $2^f$ is bounded by the product over remaining free positions $i$ of
$$
 \left|\cos\!\left(\frac{\pi p(k+hG^2\beta d)}{3^{t-i}}\right)\right|.
$$
Averaging over $\beta$ gives $\rho^{f-v-g-B}$ as an upper bound. The first $v+g$ levels can be fixed. Thereafter each free trit gives two distinct children because the remaining slope is a unit. Fixed $y$ digits remove at most $B$ more factors.

Finally sum with weights $2^{f-2t}$, exactly the difference law for two **unrestricted** independent clean words. For $g<t$ its valuation has mass $2^{-g-1}$, and conditional on this, $f-g$ is binomial with parameters $t-g-1,1/2$. Thus the sum of the weights times $\rho^{f-g}$ is $O(\lambda^t)$, $\lambda=(1+\rho)/2$. Taking square roots by Cauchy–Schwarz and restoring the polynomial costs bounds the original sum divided by $M\delta$ by
$$
 \mathrm{poly}(J)\,2^B3^{4\ell}\rho^{-(v+B)/2}\lambda^{t/2}.
$$
The base-three exponential rate is below $-0.007$ before polynomial factors, whereas we need only $-0.0025$. This completes the counting proof.

### From counting to isolation

Condition on the first two properties, with clean prescribed words. Write $X=2^n$. For an even nonzero shift $d$, put $r=1+v_3(d)$. Cubing gives $2^d=1+3^r U$ for a 3-adic unit $U$, with inverses allowed. Odd shifts give units trit 2 immediately. If $r>K$, the first 2 is inherited.

For $\ell\le r\le K$, examine $\ell$ trits starting at $r$. They are the original block plus $U(X\bmod3^\ell)$ modulo $3^\ell$. The two blocks are disjoint. At each position two free input bits have coefficients 1 and a unit modulo 3, so at most three of the four choices avoid a 2, whatever the incoming carry. The units trit and possible fixed 2 cost only an absolute factor. By the counting lemma the chance of avoiding a 2 here is $O((3/4)^\ell)$.

For $r<\ell$ suppose the shifted output is clean throughout its lowest $2\ell$ trits. Then the balanced digit at position $i$ of $UX$ must equal the difference of the two output digits at position $i+r$, for $0\le i<2\ell-r$. This follows from uniqueness of balanced residues modulo a power of 3. A nonzero sign forces the original bit at $i+r$. The balanced digit depends only on the original digits through $i$, and changing bit $i$ changes it modulo 3. Pair disjoint adjacent sites in the chains of positions spaced by $r$ among the lowest $2\ell$ sites. There are at least $(2\ell-r)/2$ pairs. Reveal unpaired bits and then the pairs in order of their lower site. At most three of four choices work for each pair. The probability is $O((3/4)^{\ell/2})$, allowing for the fixed units trit.

Modulo $3^{K+\ell}$ all sums of at most $w=\lfloor10^{-6}J\rfloor$ terms of the form $\pm3^i,\pm2\cdot3^i$ have at most
$$
 \binom{4(K+\ell)+w}{w}<\exp(0.000017J)
$$
residues, by counting multisets and the elementary binomial bound. This modulus determines all required even-shift tests by periodicity when the parity is held fixed. The weaker probability above saves more than $\exp(0.000071J)$ as a factor for large $J$. A union bound proves the edit claim outside a vanishing fraction. For an actual edit the lowest changed trit determines the valuation. If that site is at most $J$, the indicated test ends before $K$.

For the geometric companions with $\ell\le r\le K$ the same estimate works. There are only $O(J^2)$ shift residues to consider since powers of three vanish past the modulus. This test ends by $2r-1$. For $60\le r<\ell$, use two disjoint blocks of length $r$, starting at 0 and $r$. The first shifted trit changes by a nonzero amount, so only one of the two original bits works. Each further pair gives at most three choices. For this test the shift needs only its coefficient after removing $3^{r-1}$ modulo $3^r$, and its parity. All gaps of size at least $r$ therefore coincide for each sign and center. The union costs at most
$$
 (1+o(1))\sum_{r=60}^\infty 4r\,\tfrac12(3/4)^{r-1}<0.000023
$$
for large $J$. The case $r>K$ was automatic. Finally, in the at most 25 positions $|r-J|\le12$, repeat the disjoint test with length 59. The extra cost is at most $(1+o(1))25\cdot4\cdot59\cdot(3/4)^{58}/2<0.00018$. This test only sees $C\bmod3^{59}$. For gaps at most 11, adding the length-50 test costs at most $(1+o(1))25\cdot4\cdot11\cdot(3/4)^{49}/2<0.00042$. This shorter test fits even the width-61 linear window after a shift of up to 11 places. More than 99.9 percent of the conditioned exponents satisfy all the claims together. This proves isolation.

There is also an interval consequence in each target block. We may simultaneously insist on a hit by $J+3\ell-1$ for all nonnegative $n+u3^i$, $i\ge0,\ 0<|u|\le3^{0.12\ell}$. There are only $O(J3^{0.12\ell})$ relevant shift residues, and $3^{0.12}\sqrt{3/4}<1$, so the same union bound costs a vanishing fraction. In particular the examples from the existence proof can sit at the center of whole verified intervals. All other exponents within distance $\lfloor3^{0.12\ell}\rfloor$ fail before the central hit, since their shift valuations are at most $0.12\ell$.

## Two finite examples that can be checked directly

Two examples at $J=103$ illustrate isolation at a tractable size. The asymptotic theorem does not supply a threshold of 103. These two examples pass a shorter middle test and their first 2 is **inside** the linear window when the twelve scales start at 103.

| Center | Exponent | First six leading trits | Positions 217 down to 198 | Latest first 2 among edits |
|---|---|---|---|---:|
| 1 | 18758997675891835751753602369549090879805618229360 | 110100 | 00010011001100011101 | 106 |
| 2 | 27859021682634508900442481137079689869436599152072 | 101111 | 10100101101011111110 | 105 |

Each original first hits a 2 at position 121. Changing one or two of the 104 original exponent trits gives 21,632 distinct neighbors per example. Every one fails earlier. The leading words are certified by repeated squaring with outward integer rounding and an exact common power of three.

In addition, every nonnegative geometric companion with coefficients $\pm1,\pm2$ and both scales at least 59 has a 2. For $r>121$ it shares the original hit. Otherwise the verifier finds a hit within 20 positions of $r$. The check uses 14,632 modular tests per example. Indeed the shift is $\pm c3^{r-1}(3^e-1)$, $e\ge1$, and all $e\ge59$ coincide for the bottom $r+59$ digits by periodicity. Negative exponents in this auxiliary check are interpreted by modular inversion.

## The remaining implication

To contradict a single fully clean power by the window theorem, it would suffice to put it in a twelve-scale family where **six other members** pass the same three windows. One would have to use information beyond cleanliness in those windows and at the leading end. The isolation theorem gives real powers passing all those tests while every other member fails. It does not exclude a mechanism using the exact equality of the entire digit sum to $2^n$.

The point worth pursuing is whether that full equality restricts the low residue and the two distant blocks jointly **when the intervening digits must all be clean too**. The carry calculation no longer needs those intervening digits for the contradiction. They are now available as an additional hypothesis in trying to produce the six companions.
