# What a low collision count would force on both sides

Use the notation of the neighboring-power bound, always with $X=2^n$ clean. Take $h=\lfloor\log_3 m\rfloor$ and all $N=m-h+1$ starts. Suppose along a sequence with $n\to\infty$ the observed collision ratio satisfies
$$
 \log D=o(h).
$$
Equivalently the unordered collision count is $m^{2-\log_3 2+o(1)}$, the minimum possible exponent for a clean word.

**Theorem.** Choose any fixed number of integer shifts $k_1,\ldots,k_b$ depending on $n$. Suppose
$$
 \min_i |k_i|\longrightarrow\infty,\qquad
 |k_i-k_j|\longrightarrow\infty\quad(i\ne j),\qquad
 -o(h)\le k_i\le(1-\varepsilon)\log_2 m
$$
for some fixed $0<\varepsilon<1$, where the lower condition means $\max_i\max(0,-k_i)=o(h)$.

At a uniformly chosen common digit position, the shifted powers $2^{n+k_i}$ have **jointly uniform** limiting ternary blocks of every fixed length. They are also asymptotically independent of the block of $X$ there, which is uniform on clean words. Thus for specified words of length $a$ in all $b+1$ powers, with the central word clean, the proportion of positions realizing them tends to
$$
 2^{-a}3^{-ab}.
$$
Words are read in ordinary most significant to least significant order. One can count blocks ending just below cuts $1,\ldots,m$ and drop the fewer than $a$ incomplete ones. Zero padding at the top or restricting to positions common to all ordinary expansions gives the same limit. The result also holds in any interval of at least $\delta m$ positions, for fixed $\delta>0$. On restricting starts this way, the collision ratio increases by at most a bounded factor and the boundary loss is $O(h/m)$.

**Sharp one-digit consequence.** Uniformly for every nonzero shift $-o(h)\le k\le(1-\varepsilon)\log_2 m$, the number of twos of $2^{n+k}$ is at least $(1/4-o(1))m$. At $k=2,-1,-2$ the limiting proportion is exactly $1/4$. For growing absolute shifts the preceding theorem gives the stronger limit $1/3$.

These conclusions also hold for central powers with $o(m)$ twos under the one-sided upper bound $C\le m^{2-\log_3 2+o(1)}$, as proved at the end of the chapter.

The result controls a single exponent under a collision hypothesis. The averaging in the conclusion is over positions in these same powers.

## A bounded influence estimate

Put $\mathrm e(x)=\exp(2\pi i x)$. For any real number $g$, let
$$
 y_d=\|g3^{-d}\|_{\mathbb R/\mathbb Z}\in[0,1/2],\quad d\in\mathbb Z,
$$
where the norm is distance to the nearest integer. For any finite consecutive range $a\le d\le b$,
$$
 \sum_{d=a}^b \sin(\pi y_d)\prod_{t=d+1}^b |\cos(\pi y_t)|<10.         \tag{5}
$$
To see this, read indices in decreasing order. Call an index large when $y_d\ge1/6$. The sine at a large index is at most $(2+\sqrt3)(1-|\cos(\pi y_d)|)$ by the half-angle identity. The total weighted cost of these terms is at most $2+\sqrt3$ by telescoping. Between successive large indices the $y_d$ triple at each step since the preceding distance was below $1/6$. A run of small indices therefore has sum of distances at most $1/4$, even if truncated. Each preceding large index contributes a factor at most $\sqrt3/2$ to the product. The total cost of the small indices is at most $\pi/(4(1-\sqrt3/2))$. Adding gives (5).

## Comparing the empirical word to fair bits

For a sampled block starting at $j$, let $x_1,\ldots,x_h$ be its trits from high to low, $Y=\sum_{r=1}^h x_r3^{-r}$. Put $K=\max_i\max(0,-k_i)$, $Q=2^K$, and let $A$ be the residue of $\lfloor X/3^{j+h}\rfloor$ modulo $Q$. This is the information above the word used to divide by powers of two. For any integer Fourier frequencies $t_0,t_1,\ldots,t_b$, put
$$
 g=t_0+\sum_{i=1}^b t_i2^{k_i}.
$$
Then $Qg$ is integral. At cut $l=j+h-i$, $0\le i<T\le h$, the joint exponential $\mathrm e(gX/3^l)$ differs from $\mathrm e(g3^i(A+Y))$ by at most $2\pi|g|3^{T-h}$. This follows by bounding the omitted lower trits.

Let $E$ denote the empirical average over starts. Let $E_0$ keep the same marginal law of $A$ and draw fresh independent fair bits for the $x_r$. For each $r$ set
$$
 p_r=\Pr(x_r=1\mid A,x_1,\ldots,x_{r-1}).
$$
The elementary entropy bound we need is
$$
 \sum_{r=1}^h E|p_r-1/2|\le
 \sqrt{h(\log D+\log Q)/2}.
$$
Indeed the entropy $H(x)$ of the word is at least $-\log\sum_w p_w^2=h\log2-\log D$ by Jensen. The conditional entropy $H(x\mid A)$ is at least $H(x)-\log Q$. Decomposing conditional entropy by the chain rule, use $\log2-H_{\mathrm{binary}}(p)\ge2(p-1/2)^2$ from the second derivative, and then Cauchy–Schwarz.

Replace successively the fresh bits by the true conditional choices, beginning with $x_1$. For the term at $i$, changing the rule at position $r$ while leaving later bits fair changes the expectation by at most
$$
 2 E|p_r-1/2|\,\sin(\pi y_{r-i})\prod_{s=r+1}^h |\cos(\pi y_{s-i})|.
$$
For fixed $r$, as $i$ runs from 0 to $T-1$, each product has upper index $h-i$ and lower index $r-i+1$. We need an upper bound on the resulting sum uniform in $r$. This requires care because the upper index moves.

Take $T=\lfloor\varepsilon h/4\rfloor$ with $0<\varepsilon<1$. If $r\le h-T$, shorten each product to the common upper index $r$ in the $y$ indices, thereby increasing it. Equation (5) now applies on $[r-T+1,r]$. If $r>h-T$, even the sum of the sines alone is $O(|g|3^{2T-h})=o(1)$ for fixed frequencies. Thus for all sufficiently large $n$ we obtain
$$
 \left|\frac1T\sum_{i=0}^{T-1}(E-E_0)\,\mathrm e(g3^i(A+Y))\right|
 \le \frac{10\sqrt{2h(\log D+\log Q)}}{T}=o(1).                  \tag{6}
$$
This avoids a loss proportional to the shift size. For each fixed $i$, averaging the true cut observation over $j$ differs from averaging over all $m$ cuts by $O(h/m)$. The earlier truncation error also tends to zero. It remains to evaluate the fair-bit expectation.

## Fourier coefficients of the comparison law

Conditional on $A$, the magnitude of the fair-bit expectation at $i$ is
$$
 \prod_{r=1}^h |\cos(\pi g3^{i-r})|.                             \tag{7}
$$

**A negative shift has nonzero frequency.** After passing to a subsequence we may fix the ordering, the signs of the shifts and the nonzero frequencies. Take the most negative participating shift $-k$. For large $n$ the reduced denominator of $g$ is $2^{k-v_2(t)}$, where $t\ne0$ is its frequency. Indeed all other contributions after multiplying by $2^k$ have higher valuation by the diverging gaps. This denominator is at least two and at most $Q$. For $r\le i$ all distances $\|g3^{i-r}\|$ are at least $1/Q$. Each consecutive run below $1/6$ in these $i$ factors has length at most $1+\log_3 Q$, by reading in the direction of tripling. For every fixed $\delta>0$ the product tends uniformly to zero on $\delta T\le i<T$ since $\log Q=o(h)$. Let $\delta$ decrease to zero.

**A positive shift has nonzero frequency and no negative shift participates.** Then $g$ is an integer and the number of nonzero balanced ternary digits of $g$ tends to infinity. For a proof, suppose on a subsequence there are boundedly many. Expand $g$ as a signed sum of distinct powers of three. Passing to a subsequence fixes the signs and counts. In the equation equating this expansion to $t_0+\sum t_i2^{k_i}$, partition terms into minimal vanishing subsums, again fixing the pattern along a subsequence. Use the [projective $S$-unit equation theorem](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/new-adv-trans-th-1988-2.pdf#page=9) with $S$ containing the primes two and three, fixed rational coefficients, and no proper nonempty vanishing subsum. It gives only finitely many projective solutions for each such subsum, hence finitely many ratios of any two participating unsigned powers. Choose a subsum containing a positive shift. Its ratio with any other term cannot take only finitely many values. Against another positive shift this follows from the unbounded gaps, and against a constant or a power of three it follows from the unbounded two-adic valuation. This proves the claim.

The balanced expansion of $g$ has length at most $(1-\varepsilon)h+O(1)$. For every nonzero digit at position $d$ the distance $\|g/3^{d+1}\|$ is at least $1/6$, since lower balanced trits sum in magnitude to less than $3^d/2$. Every one of these factors occurs in (7) for $0\le i<T$. Thus (7) tends uniformly to zero.

**Only the central frequency participates.** For $g=t_0$ all terms involving $A$ and the first $i$ trits disappear from the exponential. The expectation converges uniformly to the Fourier coefficient of $\sum_{r\ge1}\xi_r3^{-r}$ for independent fair $0,1$ bits $\xi_r$, by the uniform tail bound.

Consequently the joint Fourier coefficients converge to those of the product of that central law and independent uniform laws on the circle. Trigonometric approximation gives convergence on boxes whose boundaries have limiting measure zero. The central law has no atoms since prescribing $a$ bits has probability $2^{-a}$. Applying this result to the ternary intervals of width $3^{-a}$ proves the theorem.

## Why a quarter is the uniform threshold

It remains to consider a single fixed nonzero shift $k$. Write $Z=\sum_{r\ge1}\xi_r3^{-r}$ for the fair central word. For positive $k$, the limiting marginal is $\{MZ\}$ with $M=2^k$, by the convergence of the central marginal and the continuity of multiplication modulo one. This distribution has no atoms. Replacing all bits by their complements preserves the law and replaces $Z$ by $1/2-Z$. Since $M$ is even, the output distribution is symmetric under reflection around $1/2$. Consequently the first trit has equal probabilities of 0 and 2. Conditional on $\xi_2,\xi_3,\ldots$, its two possible values are distinct since $3\nmid M$. Hence its probability of 1 is at most $1/2$, and the probability of 2 is at least $1/4$. For $M=4$ the two possibilities add the first two bits without a carry, giving probability exactly $1/4$.

For a fixed negative shift let $Q=2^{-k}$. Equations (6) and (7) for a single frequency $g=t/Q$ give the limiting law $(U+Z)/Q$, where $U$ is independent and uniform on the integers from 0 to $Q-1$. Indeed the limiting Fourier coefficients vanish when $Q\nmid t$ by the negative-shift argument with a constant denominator greater than one. When $Q\mid t$, the same argument as for the central frequency gives the coefficient of $Z$ at $t/Q$. These are exactly the coefficients of the asserted distribution. Its first trit is a 2 when $U+Z\ge 2Q/3$. For $Q=3v+1$ this has probability $v/Q$, since $Z\le1/2$. For $Q=3v+2$ the probability is $(v+1/2)/Q$, since $\Pr(Z\ge1/3)=1/2$. Both are at least $1/4$ for the possible $Q\ge2$, with equality at $Q=2,4$.

If the uniform bound failed on a sequence, pass to a subsequence on which the shift is constant or its absolute value tends to infinity. The fixed-shift results or the joint theorem contradict the failure in each case.

## The collision count at the shifted powers

Even when a growing shift $|k|=o(h)$ gives uniform frequencies for every fixed word, the number of equal pairs of full length $h$ in $2^{n+k}$ is still
$$
 m^{2-\log_3 2+o(1)}.
$$
To see this take common starts where the $h$-word is defined in both powers. On multiplication by $2^{|k|}$, any source word has at most $2^{|k|}$ possible images by the incoming carry. Any output word has at most $2^{|k|}$ possible sources by inversion modulo $3^h$ after specifying the carry. Thus each marginal sum of squared empirical probabilities is between the corresponding joint sum and $2^{|k|}$ times that sum, by Cauchy–Schwarz. This transfers the exponent between the two powers. Restricting to common starts costs at most $O(hm)$ pairs at the ends, negligible at the stated exponent.

## Extension to powers with a sparse set of twos

The whole limit law and sharp quarter bound remain valid if $X=2^n$ has $o(m)$ twos and
$$
 C\le m^{2-\log_3 2+o(1)} .
$$
Here $p_w$ and $D$ are computed on all ternary words. In fact the lower exponent bound for $C$ follows in this regime. This extension also applies on every interval of proportional length.

To check the entropy comparison let $d_r$ be the conditional probability of a 2 given $A,x_1,\ldots,x_{r-1}$. Write $p_r'$ for the conditional probability of a 1 given that the current trit is not a 2, using $1/2$ if $d_r=1$. Then $\tau=h^{-1}\sum_r E d_r=o(1)$ by counting incidences with twos. Splitting each conditional entropy according to whether the trit is a 2 gives
$$
 h\log2-\log D-\log Q\le H(x\mid A)
 \le h H_{\mathrm{binary}}(\tau)+h\log 2
   -2\sum_r E[(1-d_r)(p_r'-1/2)^2] .
$$
The upper collision bound implies $\log D\le o(h)$. Thus $\log D=o(h)$ and
$$
 \sum_r E[(1-d_r)|p_r'-1/2|+2d_r]=o(h)
$$
by Cauchy–Schwarz. This last sum suffices in (6). Indeed one can compare first with a mixture of fair bits and a 2 with probability $d_r$, then remove that 2 component. In the bound for changing position $r$ the envelope $2\sin(\pi y_{r-i})$ for comparing digits 0 and 1 is replaced by at most twice that envelope for comparing a 2 with either bit, by the triangle inequality. The remaining proof is unchanged. For the collision transfer to a shift of size $o(h)$, the bound on paired words already allowed every input trit.

**Limitation.** The conclusion is conditional on a small collision ratio for a clean central power. It is fully compatible with such an isolated power. No lower bound forcing a two in the central power follows here.
