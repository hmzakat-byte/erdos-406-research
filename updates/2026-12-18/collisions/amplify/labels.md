# Distinguishing collisions by integer factors

Suppose $X=2^n$ is clean with $m$ ternary trits $x_i$, in order from the units upward. Let $P_I=X\bmod 3^I$ and $H_I=\lfloor X/3^I\rfloor$. Fix $k\ge5$, $b=m-k$, $m>2k$, and $0\le h<b$. Take the cuts
$$
 b\le I<J\le m-4.
$$
Keep a pair if the $h$ trits immediately below $I$ and $J$ are identical. Overlap is permitted. With $h=0$ keep all pairs. Put
$$
 d=J-I,\quad U=3^d-1,\quad C_I=4+x_I,\qquad
 B_{IJ}=3^dP_{I-h}-P_{J-h}+C_I3^J,\qquad Z_{IJ}=B_{IJ}/U .
$$
The offset $C_I$ is chosen just once per left cut. Its low trit separates the fractions, even on runs of a single symbol.

**Divisor bound.** For any selection of $r\ge1$ retained pairs, let $L$ be the least common multiple of the odd parts of their $B_{IJ}$. Then
$$
 \log_3 L\ \ge\ \frac{r(m-2k)^2}{m-2k+3k(r-1)}.                  \tag{1}
$$
In particular at $h=\lfloor\log_3 m\rfloor$ take $k=2^h+\lceil\sqrt m\rceil+3$. For all sufficiently large $m$ the retained pairs give
$$
 \log_3 L\ge (1/3-o(1))m^{2-\log_3 2}.
$$
For $h=0$ and $k=\lfloor m^{1/3}\rfloor$ the bound becomes $(1/5-o(1))m^{5/3}$. These are two-cut integers with an added offset. Their odd factors are not asserted to divide $X$.

**Product bound.** Let $s$ be a positive integer with $3ks\le b$. All multisets of at most $s$ retained pairs give different products of the $Z_{IJ}$ even after removing powers of two and reducing odd prime exponents modulo $K$, whenever
$$
 K\in\{3^e,2\cdot3^e\},\quad K\ge2,\quad e\ge0,\qquad
 K(b-e-1)\ge s(m+k).                                          \tag{2}
$$
Here $e$ is integral. For $s=1$, $K=2$ works if $4k\le m$ and $k\ge5$. Thus the odd square classes of the positive integers $B_{IJ}U$ must be distinct and nontrivial. The choice of $k$ at logarithmic $h$ allows $s$ growing on the order of $m^{1-\log_3 2}$ with suitable $K$. With $r$ retained pairs this yields $\binom{r+s}{s}$ distinct classes.

## Why the labels separate

The matching blocks imply
$$
 B_{IJ}=3^dP_I-P_J+C_I3^J=UX-3^b T,\qquad
 T=3^{J-b}(H_I-H_J-C_I).
$$
In fact, for the displayed definition of $B_{IJ}$ the congruence $B_{IJ}\equiv UX\bmod 3^J$ is equivalent to the match, by subtracting the two $h$-trit integers and using the size of their difference. We have $H_J\ge27$ and $H_I\ge3H_J$, so $T>0$. Also $U<3^k$ and $T+U<3^{2k}$, since $J-b\le k-4$ and $H_I<3^k$.

Put $W_d=H_I\bmod3^d$. For a retained pair,
$$
 Z_{IJ}=P_I+3^I\left(C_I-\frac{W_d-C_I}{3^d-1}\right).
$$
The bounds $0\le W_d\le (3^d-1)/2$ and $0\le P_I<3^I/2$ give
$$
 (7/2)3^I<Z_{IJ}<8\cdot3^I.
$$
This distinguishes different left cuts. For the same $I$ suppose two gaps $d<f$ gave the same value. Write $W_f=W_d+3^d V$. Then
$$
 (W_d-C_I)(3^{f-d}-1)=V(3^d-1).
$$
Modulo three this says $V\equiv W_d-C_I\equiv2$, impossible for a clean subword $V$. Thus all the $Z_{IJ}$ are different. They are also less than $X$ by the positivity of $T$.

## How large the odd parts must be

Every $B_{IJ}$ is prime to three, and $3^J<B_{IJ}<3^{J+2}$ follows from the prefix formula. Since $0<H_I-H_J-C_I<3^k<2^n$, the exact identity with $UX$ shows
$$
 2^{v_2(B_{IJ})}=2^{v_2(H_I-H_J-C_I)}<3^k .
$$
Each odd part therefore exceeds $3^{m-2k}$. The common divisor of any two $B$ values divides $UT'-U'T$ by eliminating $X$ and canceling $3^b$. This determinant is nonzero by separation, and its magnitude is less than $3^{3k}$.

For every odd prime power $p^a$ dividing $L$, let $r_{p^a}$ count the selected odd parts divisible by it. With weights $\log_3p$, the sum of these counts is some $S>r(m-2k)$, and the sum of their squares is at most $S+3kr(r-1)$ by the determinant bound. The sum of the weights alone is $\log_3 L$. Cauchy–Schwarz gives (1) since $S^2/(S+3kr(r-1))$ is increasing. At positive $h$ there are $k-3$ cuts and at most $2^h$ block values, so $r\ge k-3-2^h$ when all matches are kept. For $k=2^h+\lceil\sqrt m\rceil+3$ we have $kr/m\to\infty$ and $k\sim2^h$. At $h=0$ use $r=\binom{k-3}2$. Substitution gives both asymptotic bounds.

## Why products separate

First rule out exact equality of the normalized products $\prod (Z/X)$. Pad both multisets to size $s$ by dummy labels $Z=X$, $U=1$, $T=0$, so that equality concerns the products of the normalized factors $Z/X$. Put $Y=X/3^b$, whose reduced denominator is $3^b$. An equality would make $Y$ a root of the integer polynomial
$$
 \prod_{i=1}^s(U_i y-T_i)\prod_{i=1}^s U'_i
 -\prod_{i=1}^s(U'_i y-T'_i)\prod_{i=1}^s U_i .
$$
For different multisets this polynomial is nonzero, since its two product terms have different multisets of roots $T_i/U_i$ by the separation already proved. Every coefficient in each product has absolute value less than $3^{3ks}$, by $U_i+T_i<3^{2k}$ and $U'_i<3^k$. Corresponding coefficients have the same weak sign, so subtraction preserves this bound. A nonzero constant cannot vanish, and in positive degree the rational root theorem would require the leading coefficient to be divisible by $3^b$. This contradicts $3ks\le b$.

Let $R$ be the ratio of the two padded products. It is $1\bmod 3^b$, has height less than $3^{s(m+k)}$ and differs from one. Here height is the larger of the numerator and denominator in lowest terms, using $B<XU<3^{m+k}$ and more precisely $B<3^m$ for genuine labels. If the odd prime exponents agreed modulo $K$, the dyadic padding would give $R=2^v W^K$ for a positive rational $W$ prime to three. Since 2 generates the units modulo $3^b$ and $K\mid 2\cdot3^{b-1}$, the congruence gives $K\mid v$. The order of 2 follows from the successive increases $v_3(4^{3^j}-1)=j+1$ by cubing.

Write $R=(A/B')^K$ in lowest terms. Then $A,B'$ are positive units at three, and $3^{b-e}$ divides one of $A-B'$ or $A+B'$. Indeed for odd $K$ the two bases agree modulo three, and for even $K$ first factor the difference of squares. Each subsequent cubing increases the valuation by one. Both candidate differences in magnitude are bounded by
$$
 A+B'<2\cdot3^{s(m+k)/K}<3^{b-e}
$$
by (2), and neither vanishes. This proves the product assertion.

**Scope.** The factor restrictions apply conditionally to a single hypothetical clean power. There is no upper bound here on the supply of odd prime factors of the auxiliary integers. In fact the separation proof works for arbitrary clean words, and only a partial binary valuation is needed for the divisor bound. The product test uses the exact power of two when padding different multiset sizes. The script *amplify/labels.py* checks the identities on all 16,384 clean unit words of length 16 with leading one. On three longer constructed clean words with sufficient binary divisibility it checks (1) and finite product cases. Those words have odd factors, so the script retains the normalization $Z/X$ before taking odd prime classes.
