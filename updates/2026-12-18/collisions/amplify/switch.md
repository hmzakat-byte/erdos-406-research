# Amplifying a single word while preserving local statistics

Count the overlapping length-$h$ ternary blocks of $X=2^n$, with $m$ its ternary length. A clean word uses only zero and one. Let $C_h$ count unordered pairs of different starts of equal blocks. Then
$$
 E_h=m-h+1+2C_h=\sum_w c_w^2,
$$
where $c_w$ is the number of occurrences of the word $w$. Set $h=\lfloor\log_3 m\rfloor$ and $\beta=\log_3 2$.

**Dichotomy.** Fix $0<\rho<1/2$ and $0\le\delta<\beta(1-2\rho)$. Suppose along some sequence of clean powers
$$
 E_h\le m^{2-\beta+\delta+o(1)}.                          \tag{1}
$$
There are at least
$$
 2^{\left(\frac{1-2\rho-\delta/\beta}{2(1-\rho)}-o(1)\right)m}       \tag{2}
$$
distinct clean $m$-trit integers $Y$ with all the following properties simultaneously.

* Their bottom $\lceil m/2\rceil+1$ and top $\lfloor\sqrt m\rfloor$ trits agree with $X$.
* For every length through $\lfloor\rho h\rfloor+1$ the count of **each individual block** equals its count in $X$. Hence all collision counts at those lengths also agree.
* Any given list of integer linear statistics of the digits can be preserved modulo specified powers of two $2^{t_j}$, provided $\sum_j 2^{t_j}=o(m/(\log m)^2)$. The list may depend on $X$. For example one can preserve the value modulo $2^{\lfloor\log_2 m-3\log_2\log_2 m\rfloor}$ and the first $\lfloor\sqrt m\rfloor$ coefficients of the polynomial $F_Y(3+z)$ modulo $2^{\lfloor(\log_2m)/3\rfloor}$, where $F_Y(T)=\sum y_iT^i$ is the digit polynomial.
* The odd parts of these integers are in **pairwise distinct square classes**. In particular at most one has square odd part, namely $X$ itself, which can always be included.

At the scale of the binary minimum $E_h=m^{2-\beta+o(1)}$, the choice $\rho=1/3$ gives $2^{m/4-o(m)}$ such integers. More generally, if $\rho=1/3$ and $\delta=\beta/6$, either $E_h>m^{2-5\beta/6}$ or there are at least $2^{m/8-o(m)}$ such integers. The result is a statement about one word subject to the given finite hypotheses. It makes no prediction of which alternative holds for a hypothetical exception.

## Reordering overlapping blocks

Read a word from the units position upward. Reserve both ends as above. In the remaining interval place $s$ consecutive chunks of length $h$ with neighboring starts spaced by $h-r$, where $r=\lfloor\rho h\rfloor$. Use the maximal number that fit, so that
$$
 s=(1/2+o(1))m/(h-r).
$$
A chunk has a boundary type given by its first $r$ and last $r$ digits. There are at most $q=2^{2r}$ types. Let $g_c$ count chunks of type $c$, and $f_w$ count chunks with full word $w$. Permute chunks arbitrarily within each type. Because their boundary trits are unchanged, the overlaps always agree. A different sequence of chunk words gives a different integer, since reading at the prescribed starts recovers each chunk.

For lengths at most $r+1$, every block that changes lies entirely within a chunk. A block crossing either outer boundary of a chunk and using a changed interior trit would have length at least $r+2$. Blocks counted twice in the overlapping portions remain unchanged. Consequently the sum of block counts over all chunks gives the same change as the count over the whole word, and that change is zero.

We restrict the permutations to short cycles in order to correct the linear statistics later. Take any $2\le L\le s$. In type $c$ use $a_c=\lfloor g_c/L\rfloor$ disjoint cycles of length $L$ and leave $b_c=g_c-La_c$ fixed points. The number of such permutations of labeled slots is $g_c!/(L^{a_c}a_c!b_c!)$. Each resulting word is reached by at most $\prod_w f_w!$ labeled permutations. Since $L^{a_c}a_c!\le s^{a_c}$, $b_c!\le L^{b_c}$, we obtain at least
$$
 \frac{\prod_c g_c!}{s^{s/L}L^s\prod_w f_w!}
 \ \ge\ \left(\frac{s^2}{e q E_h L s^{1/L}}\right)^s            \tag{3}
$$
distinct words. For the last step use $g!\ge(g/e)^g$ and convexity of $x\log x$, with zero terms omitted. Also
$$
 \prod_w f_w!\le \prod_{w:f_w>0} f_w^{f_w}
 \le \left(\frac{\sum_w f_w^2}{s}\right)^s\le (E_h/s)^s
$$
by the arithmetic-geometric mean inequality. No independence of adjacent chunks has been used.

## Simultaneous arithmetic constraints

Let $G=\prod_j\mathbb Z/2^{t_j}\mathbb Z$ and $D=\sum_j(2^{t_j}-1)$. Any list of more than $D$ elements of $G$ contains a nonempty sublist of sum zero. To prove this, use the algebra over the two-element field with basis $[g]$ and multiplication $[g][g']=[g+g']$. Writing $e_j$ for the standard generators and $1=[0]$, each $u_j=1+[e_j]$ satisfies $u_j^{2^{t_j}}=0$ by repeated squaring. Every $1+[g]$ is a polynomial in the $u_j$ with zero constant term by expanding $[g]=\prod_j(1+u_j)^{g_j}$. Thus a product of more than $D$ factors $1+[g]$ is zero, since every monomial vanishes. If there were no nonempty zero-sum sublist its coefficient of $[0]$ would be one, a contradiction.

For each distinct word in (3) choose one realizing permutation. Assign each cycle the change in all the chosen linear tests as an element of $G$. Cycles act on disjoint interiors, so the changes add. Repeatedly remove nonempty zero-sum sublists from the list of changes until at most $D$ cycles remain. **Reset just the remaining cycles** to the original chunks. The cycles kept in the permutation have total change zero. The same proof works for a single arbitrary modulus $M$ with $D=M-1$, by using repetition among $M+1$ partial sums in $\mathbb Z/M\mathbb Z$.

Resetting changes at most $LD$ chunk words. Any corrected output has at most $((s+1)2^h)^{LD}$ possible precursors, by recording at most $LD$ slot indices and old chunk words, padding with a null index. Therefore a finite lower bound on the number of corrected outputs is (3) divided by this factor. A sharper bound uses the exact labeled permutation count divided by $\prod_w f_w!$ in place of (3) and replaces the correction loss by
$$
 \sum_{i=0}^{\min(s,LD)}\binom si 2^{(h-2r)i}.
$$

With $L=\lceil\log_2 m\rceil$, the correction loses $o(m)$ bits. From (1) the logarithm to base two of the quantity in parentheses in (3) is at least $(1-2\rho-\delta/\beta-o(1))h$. This proves (2).

## What the suffix forces

Put $b=\lceil m/2\rceil+1$. Any two outputs $Y,Z$ are units at three, and $Y/Z\equiv1\pmod{3^b}$. If their odd parts had square ratio, then $Y/Z=2^k R^2$ for some integer $k$ and positive rational $R$ prime to three. Reducing modulo three forces $k$ even. Write $Y/Z=(A/B)^2$ in lowest terms. Then $A,B<3^{m/2}$ and $3^b\mid (A-B)(A+B)$. Only one factor can be divisible by three, and $A+B<3^b$. Thus $A=B$. This proves separation. In particular, if $Y\ne X$ then its odd part has an odd prime with odd valuation.

One can also limit the binary agreement from above. The difference $Y-X$ is divisible by $3^b$ and its quotient in absolute value is less than $3^{m-b-\lfloor\sqrt m\rfloor}$. For $Y\ne X$ the binary valuation of the difference is below $(m-b-\lfloor\sqrt m\rfloor)\log_2 3$, hence below $n$ for large $m$. This is also the valuation of $Y$. The amplification gives many clean integers agreeing in the tests but only one power of two. It cannot alone contradict an estimate on the number of genuine exponents.

**Check.** The accompanying *amplify/switch.py* exhaustively permutes small words, verifies the count and valuation assertions and tests the zero-sum correction. The asymptotic implications are the written arguments above.
