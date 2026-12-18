# Collision counts after fixing a suffix

Fix the low $G$ ternary digits of $2^n$, with $G\ge1$. Any word ending in a nonzero digit is possible. It determines one class of exponents modulo $P_G=2\cdot3^{G-1}$, since $2$ has this order modulo $3^G$. Indeed $v_3(4^{3^j}-1)=j+1$ by cubing, and the number of units is $P_G$. Take any $M$ consecutive exponents **in that class**,
$$
 n=n_0+P_G t,\qquad 0\le t<M,\qquad n_0\ge0.
$$
This includes any prescribed clean suffix with units digit one. Put $T=\log_3 M$. Positions start at zero on the right, with leading zeros allowed. The estimates are uniform in the starting point and the prescribed word.

## Main result

Fix $0<\varepsilon<1$ and $0<\delta<1/12$. If $G\le(1-\varepsilon)T$, take the next $L=\lfloor T^{3/2-\delta}/2\rfloor$ positions starting at $G$. For each $h$, let $C_h(n)$ count unordered pairs of different starts of identical $h$-trit blocks wholly inside that window. Overlaps count.

**Concentration.** For any fixed $0<\eta\le1$, except for a fraction $O(\exp(-c T^\nu))$ of these $M$ exponents, simultaneously for every $1\le h\le(2-\eta)\log_3 L$,
$$
 C_h(n)=\left(1+O(L^{-\eta/4})\right)
           \binom{L-h+1}{2}3^{-h},
 \qquad \nu=\min(\delta/2,\eta/16).
 \tag{1}
$$
In particular at $h=\lfloor\log_3 L\rfloor$ the collision count is $O(L)$. A clean window would instead give at least a constant times $L^{2-\log_3 2}$ pairs by Cauchy–Schwarz. This proves an individual collision estimate on a growing piece of almost every power in the class.

**Longest repeats.** At the much sparser scale $h=2\log_3 L+O(1)$ the fraction having **no** repeated $h$-trit block is
$$
 \exp\left(-\frac{L^2}{3^{h+1}}\right)+o(1).
 \tag{2}
$$
In particular the factor $1/3$ in the exponent replaces $1/2$ from counting individual pairs. Extending an existing match by one position should not be counted as a new start of a run of matches.

An equivalent application of (1) is to an arbitrary interval of $N$ consecutive exponents. Prescribe any $G\le(1/2-\varepsilon')\log_3 N$ low digits with units digit nonzero, for fixed $0<\varepsilon'<1/2$. Then $M=N/P_G+O(1)$, so $G\le (1-\varepsilon)T$ for some fixed $\varepsilon>0$. The conclusion applies separately in every such class, even classes selected for passing an unusually stringent test at the lower end.

### A genuine limit on the prescription

For general suffixes the coefficient $1/2$ cannot be increased in this contiguous-window statement. Take integers $G>T$ with $G/T$ a fixed rational larger than one, $M=3^T$, $N=P_G M$. Write $2^{P_G}=1+3^G\lambda$ with $\lambda$ a unit at three. Choose $1\le z<3^G$ with $z\lambda\equiv1\pmod {3^G}$ and take $n_0$ with $2^{n_0}\equiv z\pmod{3^{2G}}$. Then
$$
 2^{n_0+P_G t}\equiv z+3^G t\pmod {3^{2G}}\qquad (0\le t<M).
$$
Every exponent in the interval $[n_0,n_0+N)$ with the prescribed suffix $z$ has zeros at every position from $G+T$ through $2G-1$. Thus at width $\lfloor\log_3 L\rfloor$ there are $\gg T^2$ collisions in the next $L$ positions for **all** members. The ratio $G/\log_3 N$ can tend to any fixed rational in $(1/2,1)$. The prescribed word $z$ need not be clean. This example does not settle the threshold for exclusively clean prescriptions.

### Arbitrarily long prescribed suffixes

There is a second version with no upper bound on $G$. Set $R=\lfloor T^{1/3-\delta}\rfloor$ and take the union of positions $i$ with
$$
 rG+\tfrac14 rT\le i+1\le rG+\tfrac34 rT,
 \qquad 1\le r\le R.                                          \tag{3}
$$
Use $L$ for the number of positions in this union. A block must lie in an actual consecutive run of positions in the union. Matches between different runs count. Write $B_h$ for the number of permissible starts. Equations (1) and (2) still hold with $B_h$ in place of $L-h+1$ in (1). When $G\ge RT$ the bands are disjoint and $L\asymp T^{5/3-2\delta}$. This includes prescribed suffixes much longer than the logarithm of the number of choices remaining.

## Proof strategy

We compare low moments of collisions with the corresponding moments in independent ternary digits. The arithmetic work is to justify this comparison on ranges much longer than the digits covered by one full modular period of the exponent interval. We give details, since the base $2^{P_G}$ changes with the prescribed suffix length. The method is inspired by Korobov's polynomial double sums and [Kerr, Mérai and Shparlinski, *On digits of Mersenne numbers*, Section 2](https://arxiv.org/pdf/2001.03380#page=6). The estimates below are derived directly. We do not assume normality of powers of two.

### A growing-degree moment estimate

Write $e(x)=\exp(2\pi i x)$ and let
$$
 J_{s,k}(X)=\int_{[0,1]^k}
 \left|\sum_{x=1}^X e(\theta_1 x+\cdots+\theta_k x^k)\right|^{2s}
 d\boldsymbol\theta .
$$
For $k\ge 1$ and either a fixed small $b>0$ or $b=1/(100k)$, there is an $s\ll k^2\log(2/b)$ such that, writing $K=k(k+1)/2$,
$$
 J_{s,k}(X)\le \exp(O(k^3\log^2(2k))) X^{2s-K+b k^2}.       \tag{4}
$$
Constants can depend on the fixed choice of $b$. For $k=1$ take $s=1$. Here is the elementary iteration, with the size of its constants made explicit.

Start at $s=K$ with $J_{s,k}(X)\le A X^{2s-K+\Delta}$, $A=1$, $\Delta=K$. One step replaces $s$ by $t=s+k$, $\Delta$ by $(1-1/k)\Delta$. Stop after $\lceil k\log(1/b)\rceil$ steps, so $t=O(k^2\log(2k))$. At each step a multiplicative cost $\exp(O(k^2\log(2k)))$ for $A$ suffices **above** the cutoff $X^{1/k}\ge C k^6$, with $C$ a large absolute constant. Below the cutoff take the maximum of the resulting constant and $\exp(O(k^3\log(2k)))$, which covers the trivial loss $X^K$ at all such inputs. The cutoff cost is therefore needed only once.

By orthogonality the moment counts equal sums on the two sides in every power from 1 to $k$. For $J_{t,k}$, coincidence of two of the first $k$ left entries contributes at most $k^2 X J_{t-1,k}\le k^2 X J_{t,k}^{1-1/t}$ by bounding the merged exponential sum by $X$ and using Hölder. If this covers at least half the count, $J_{t,k}\le(2k^2 X)^t$. Here $t\ge K$, and $(2k^2)^t=\exp(O(k^2\log^2(2k)))$ fits inside the same maximum $\exp(O(k^3\log(2k)))$ used for the cutoff. This alternative needs no repeated cost.

For distinct first entries, let $Y=X^{1/k}$. Choose $k^3+1$ primes in $(Y,100Y]$. To verify availability, set $\theta(y)=\sum_{p\le y}\log p$ over primes. The divisibility of $\binom{2m}m$ by every prime in $(m,2m]$ gives $\theta(y)\le4y\log 2$ by summing dyadic intervals. Conversely $\binom{2m}m\ge4^m/(2m+1)$ divides $\operatorname{lcm}(1,\ldots,2m)$, by the factorial formula for each valuation. The logarithm of the latter differs from $\theta(2m)$ by $O(\sqrt m\log m)$ by the preceding upper bound on the higher powers. Thus $\theta(y)\ge y/3$ for large $y$, giving the required primes above the cutoff. The product of the pairwise differences of any distinct tuple has absolute value at most $X^{k(k-1)/2}$. Some chosen prime $p$ avoids this product.

Let $f$ be the sum defining the moment and $F_p$ the portion of $f^k$ restricted to tuples with distinct residues modulo $p$. Summing these restricted counts over the chosen primes and applying Cauchy–Schwarz to each integral $\int F_p f^s\overline{f}^t$ bounds $J_{t,k}$ by $4(k^3+1)^2$ times the largest $\int |F_p|^2|f|^{2s}$. Splitting $f$ by residues modulo $p$ and using Hölder costs $p^{2s}$ times the largest such integral with all $2s$ remaining entries in a common class $a$.

Fix the first left tuple. Translating entries by $-a$ shows the corresponding first right tuple has prescribed power sums modulo $p^i$ in degree $i$. There are at most $k!p^{k(k-1)/2}$ such tuples. Lifting each target to modulus $p^k$ costs $\prod_{i=1}^kp^{k-i}$. For fixed lifts, Newton identities with $p>k$ give at most $k!$ ordered choices modulo $p$. The matrix for lifting distinct residues has entries $i(x_j-a)^{i-1}$ and is invertible modulo $p$ by Vandermonde. Each lifts uniquely from one precision to the next, and $p^k\ge X$. The remaining entries, after translation and division by $p$, have prescribed power-sum differences on an interval of length at most $\lceil X/p\rceil$. Their count is bounded by $J_{s,k}(\lceil X/p\rceil)$ by Fourier inversion and the triangle inequality. Hence
$$
 J_{t,k}(X)\le4(k^3+1)^2 k! X^k p^{2s+k(k-1)/2}J_{s,k}(\lceil X/p\rceil).
$$
Substitution, using $\lceil X/p\rceil\le2X/p$, leaves a factor $p^{k^2-\Delta}$. The bound $p\le100X^{1/k}$ gives precisely the stated step and constant cost. This proves (4).

### A double sum at exact rational coefficients

For reduced fractions $a_j/q_j$ with $q_j>0$, set $S=X^{-2}\sum_{x,y=1}^X e(\sum_{j=1}^k(a_j/q_j)(xy)^j)$. Let $\mu$ be the probability mass of the difference of two sums of $s$ independent vectors $(x,\ldots,x^k)$ on each side, with each $x$ uniform in $[1,X]$. Hölder first in $y$, then in the choices of the two $s$-tuples of $x$ gives
$$
 |S|^{4s^2}\le
 \sum_{u,v}\mu(u)\mu(v)e\left(\sum_{j=1}^k a_j u_jv_j/q_j\right).
$$
In detail, after the first $2s$-th power the upper bound is the average over the two $x$-tuples of a single sum over $y$. Raising to $2s$ once more and moving this power onto the inner sum produces the two $y$-tuples. Fourier inversion gives $\|\mu\|_2^2\le\|\mu\|_\infty\le J_{s,k}(X)/X^{2s}$.

The matrix on the right is a tensor product over the $k$ coordinate intervals of sizes $D_j=2sX^j+1$. Its operator norm is the product of the separate norms. The $j$th norm is at most $D_j$, and also at most $\lceil D_j/q_j\rceil\sqrt{q_j}$ by grouping the rows and columns by residue and using orthogonality of the complete Fourier matrix. Consequently
$$
 |S|^{4s^2}\le
 \frac{J_{s,k}(X)}{X^{2s}}\prod_{j=1}^k
 D_j\min\left(1,q_j^{-1/2}+\frac{q_j^{1/2}}{D_j}\right).
 \tag{5}
$$

### Which frequencies cancel

Set $g=2^{P_G}$, so $v_3(g-1)=G$. For $3\nmid z$ we claim
$$
 \left|\frac1M\sum_{t=0}^{M-1}e(zg^t/3^\gamma)\right|
 \le \exp(-c T^{2\delta}) .                                  \tag{6}
$$
This holds for all large $T$ in either of the following ranges.

* If $G\le(1-\varepsilon)T$, take $G<\gamma\le G+L$ with $L$ as in the main result.
* For arbitrary $G$, take $\gamma$ in (3) in place of $i+1$, with the coefficients $1/4,3/4$ widened to $1/8,7/8$.

For the first case let $a=\varepsilon/8$ and $R=\lfloor T^{1/2-\delta}\rfloor$. For $G<\gamma<G+aT$ one full period consists of the entire class $1\bmod 3^G$, by successive cubing. Its sum vanishes and the remainder costs at most $3^{\gamma-G}/M$. All other $\gamma$ occur in some band
$$
 rG+arT\le\gamma\le rG+(1-a)rT,\qquad 1\le r\le R .
$$
Indeed consecutive bands overlap because $G\le(1-3a)T$. In the second case use $a=1/8$ and $R$ as in (3).

Fix such $r$, put $w=aT/10$, $X=3^{\lfloor w\rfloor}$ and
$$
 u=\lfloor\gamma/r-G-w\rfloor,\qquad
 \lambda=G+u-\tfrac12,\qquad k=\lfloor\gamma/\lambda\rfloor.
$$
For large $T$, $u\ge0$, $\lambda\ge 8w$, $r\le k\le 2r$. Average the original sum over shifts $t\mapsto t+3^u xy$ for $1\le x,y\le X$. This changes the normalized sum by at most $2\cdot3^uX^2/M\ll3^{-aT/2}$ by the endpoints.

For fixed $t$, expand $g^{3^u xy}=\exp(xy\log(g^{3^u}))$ in the 3-adics. The logarithm has valuation $G+u$ by its series and successive cubing. The degree-$j$ coefficient, including the unit $zg^t$, has valuation
$$
 (G+u)j-v_3(j!)=\lambda j+s_3(j)/2
$$
where $s_3(j)$ is the ternary digit sum, by summing $\lfloor j/3^i\rfloor$. All terms above $k$ therefore vanish modulo $3^\gamma$. Taking integer representatives of the coefficients and dividing by $3^\gamma$ gives (5) up to a constant phase, with
$$
 q_j=3^{\max(0,\gamma-\lambda j-s_3(j)/2)} .
$$
At $j=r$, $\gamma-\lambda r=rw+O(r)$, so $X^{0.9r}\le q_r\le X^{1.1r}$. The factor inside the minimum in (5) is at most $X^{-r/3}$. In the first range we also have $\lambda\le 2T$. For $r-\lfloor ar/1000\rfloor\le j\le r$ the same comparison gives $X^{0.8j}\le q_j\le X^{1.2j}$ for large $T$, saving $X^{-j/3}$ at each such index. Thus in this range the product of the minimum factors is at most $X^{-c_a k^2}$ for some $c_a>0$.

Since $\prod D_j\le(2s+1)^k X^{k(k+1)/2}$, in the first range choose $b<c_a/2$ fixed in (4). In the second use $b=1/(100k)$ and the saving at $r$ alone. The extra logarithmic cost $O(k^3\log^2(2k))$ in (4) is $o(k^2 T)$ in the first range and $o(kT)$ in the second. Taking $4s^2$-th roots, the resulting bounds are
$$
 |S|\le
 \begin{cases}
 \exp(-c_a' T/k^2)&\text{first range},\\
 \exp(-c T/(k^3\log^2(2k)))&\text{second range}.
 \end{cases}
$$
Both imply (6) after summing over $t$ and including the endpoint cost, since $k\le2R$. Constants may decrease between estimates.

### Low moments transfer to genuine powers

Choose at most $T^{\delta/2}$ blocks, each of width $O(\log T)$ in the permitted window. We claim the probability of any event on their digits differs from its probability for independent uniform trits by $O(\exp(-cT^\delta))$. Repeated observations of the same position use the same trit. There are only $\exp(O(T^{\delta/2}\log T))$ configurations. It suffices to check a single prescription on $m=O(T^{\delta/2}\log T)$ distinct positions.

For $G\le T^3$ work modulo $3^{\gamma_*}$, with $\gamma_*$ the largest selected position plus one. The indicator of one specified digit at $i$ is lifted from an interval modulo $3^{i+1}$. Its normalized Fourier coefficients have sum of absolute values $O(i+1)$ by the geometric series and the harmonic sum. The product thus has Fourier norm $\exp(O(m\log T))$. Its constant coefficient is $3^{-m}$. For a nonconstant character of reduced denominator $3^\gamma$ to occur, position $\gamma-1$ must have been selected. Otherwise averaging that trit alone against the character gives zero. This argument uses the coefficients of the full product. Estimate (6) now proves the claim.

For $G>T^3$ only the separated bands need consideration. Here is a truncation argument to make the estimate independent of $G$. Set $H=\lfloor\exp(T^\delta)\rfloor$. For a digit at $i$, use the indicator of its third of the circle at $2^n/3^{i+1}$, convolved with the nonnegative kernel
$$
 F_H(x)=H^{-1}\left|\sum_{j=0}^{H-1}e(jx)\right|^2 .
$$
This polynomial takes values in $[0,1]$ after convolution, has frequencies $|j|<H$ and Fourier norm $O(\log H)$. Away from arcs of radius $H^{-1/2}$ around the boundaries, its error is $O(H^{-1/2})$ by integrating $F_H(x)\ll 1/(H\|x\|^2)$, where $\|x\|$ denotes distance to the nearest integer. The probability of these arcs is $O(H^{-1/2})$ also for the actual powers. Indeed twice the convolution of the doubled arcs with $F_H$ majorizes their indicator for large $H$, its constant term is $O(H^{-1/2})$ and all nonzero frequencies satisfy (6) after reduction, since $\log_3 H=o(T)$ and the bands were widened. Replacing the product by its smoothed version thus costs $O(m H^{-1/2})$.

Group frequencies in the product by band. For a band with selected indices $i+1$ from $d$ to $D$, its phase coefficient is
$$
 3^{-D} A,\qquad A=\sum_i a_i3^{D-i-1},\qquad |A|\le mH3^{D-d}.
$$
If $A\ne0$ the reduced denominator exponent lies in $[d-\log_3(mH),D]$ inside the widened band. Across bands the largest nonzero denominator exponent is unique, so it remains the exponent after adding. Estimate (6) controls all such terms, at Fourier cost $\exp(O(m\log T))$. The terms with every $A=0$ give exactly the integral obtained using an independent uniform circle variable for each band and multiplying it by $3^{D-i-1}$ at position $i$. Removing the smoothing costs $O(m H^{-1/2})$ there too. The resulting digits are independent uniform trits, proving the claim.

## From low moments to the pair count

In either window $T\ll L\ll T^2$, and the number of runs of consecutive positions is at most $1+T^{1/3}$. Thus $B_h\sim L$ for $h=O(\log T)$. Put $p=3^{-h}$, $A=\binom{B_h}2 p$ and first use independent digits. A single pair, even overlapping, matches with probability $p$. Each equality joins a position to one a fixed distance farther on. There are $h$ edges forming disjoint paths, hence $h$ independent equality constraints.

For even $s\ge2$ and $L^2p\ge1$ we have
$$
 \mathbf E(C_h-A)^s\le (C s^2 h^2)^s(L^2p)^{s/2} .             \tag{7}
$$
Expand as products of $s$ centered match indicators. Sort the $2s$ labeled starts and form clusters, starting a new cluster at gaps at least $h$. Different clusters use disjoint digits. A cluster with just one labeled start makes the expectation zero by averaging its fresh block. There are therefore $v\le s$ clusters. For fixed $v$ there are at most $(2s)! 2^{2s}L^v h^{2s}$ possible lists, by choosing the order, separators, first starts and internal gaps.

Expand each product into at most $2^s$ terms by replacing some indicators by $-p$. Each term in absolute expectation costs at most $p^{v/2}$. Indeed each omitted edge pays $p$ and can account for at most two vertices that disappear. On the remaining cluster graph a component with $w\ge2$ vertices pays at most $p^{w-1}$ by retaining a spanning tree and revealing fresh clusters along it. A singleton component with a loop pays at most $p$ by the single-pair calculation. This proves the claimed cost. Summing and using $L\sqrt p\ge1$ gives (7).

Take $s$ the largest even integer below $T^\nu/4$. The moment on actual powers differs by at most $O(\exp(-c T^\delta))$, since at most $(2L^2)^s$ terms use at most $2s$ blocks apiece. For $h\le(2-\eta)\log_3 L$ we have $L^2p\ge L^\eta$. At threshold $A L^{-\eta/4}$, Markov's inequality and (7) give probability at most
$$
 (C' s^2 h^2 L^{-\eta/4})^s+O(\exp(-cT^\delta)).
$$
The base tends to zero by the choice of $\nu$. Summation over $h$ proves (1).

## Why the longest-repeat constant is different

For $h=2\log_3 L+O(1)$ count only matches for which the preceding digits differ, or at least one preceding position is outside the window. Write $Z$ for this count. Every match extends backwards until such a start occurs, so $Z=0$ exactly when $C_h=0$. We prove for each fixed $s\ge1$,
$$
 \mathbf E[Z(Z-1)\cdots(Z-s+1)]
 =\left(\frac{L^2}{3^{h+1}}\right)^s+o(1).
$$
The digit comparison transfers these moments, so we may use independent digits. For $(1+o(1))(L^2/2)^s$ ordered lists of $s$ distinct pairs, all $2s$ starts are separated by more than $h$ and all have predecessors in the window. These contribute the main term by independence, with probability $((2/3)p)^s$. Lists with separated starts but a missing predecessor contribute $o(1)$ since there are $o(L)$ boundary starts and the match probability is $p^s$.

For the remaining lists, cluster at gaps at most $h$ so that predecessor digits in different clusters are disjoint too. A fixed cluster pattern with $v$ vertices has $O_s(L^v h^{2s})$ lists. A connected component with $w\ge3$ vertices pays at most $p^{w-1}$ by the spanning tree argument. A one-vertex component pays at most $p$. Either saves at least $L^{-1}$ relative to $L^{-w}$, since $p\asymp L^{-2}$. A two-vertex component with at least two edges pays at most $p^2$. For a loop and a crossing this follows by revealing the loop first. For two crossings with different shifts the equality graph is the union of two matchings between disjoint digit sets. There is no cycle, since alternating the two shifts moves along one side by a constant nonzero displacement. Thus all $2h$ equality edges cost $p^2$. For equal shifts, distinct starts separated by at most $h$ are incompatible, since the later pair has matching predecessors. Greater separation costs $p^2$ by disjointness. These bounds cover all components other than a single edge between two vertices, so every remaining pattern contributes $o(1)$.

Finally, upper and lower inclusion-exclusion truncations give (2), since $L^2/3^{h+1}$ stays bounded and the exponential series converges uniformly there. Equivalently, on subsequences where the parameter converges, the number of starts of runs of matches has the corresponding Poisson law by the factorial moments.

**Boundary of the result.** The proof averages over the remaining exponents in one class. The exceptional fraction in (1) may still contain many isolated exponents. The window also covers only a small fraction of a typical power. Neither estimate implies finiteness of clean powers.

## A related cancellation estimate for powers of three modulo powers of two

The same argument gives the following useful bound. For integers $H\ge3$, $s\ge4$, $v\ge0$, uniformly in odd $c$,
$$
 \frac1H\left|\sum_{t=v}^{v+H-1}e(c3^t/2^s)\right|
 \ll\exp\left(-c_0\min\left(\log H,\frac{(\log H)^3}{s^2}\right)\right),
 \qquad c_0>0\ \text{absolute}.                             \tag{8}
$$
In particular the normalized sum tends uniformly to zero as soon as $\log H/s^{2/3}\to\infty$. The restriction $s\ge4$ avoids the noncancelling complete sums at small moduli.

For $s>(\log H)^{3/2}$ the bound is trivial with an absolute multiplicative constant. In the remaining range split the exponents by parity and absorb the first power on each progression into the odd coefficient. Now use $g=9$, $M$ the length of one piece, $T=\log_2 M$ and $G=v_2(9-1)=3$. For large $T$, $G\le T/2$. Here $v_2(9^{2^j}-1)=3+j$ by squaring, and a full period traverses exactly the integers congruent to one modulo eight. This proves cancellation for $3<s<3+T/16$ by the same full-period estimate as before.

Otherwise use the first-range proof of (6) with $a=1/16$, $\gamma=s$, powers of two in place of powers of three, and take the **least** $r$ whose band contains $s$. We drop the earlier cap $R$ on $r$. Overlap of the bands gives $r=\lceil s/(3+15T/16)\rceil\ll 1+s/T\ll\sqrt T$. At shift $2^u xy$ the logarithm has valuation $3+u$, and the exponential coefficient has valuation $j(3+u-1)+s_2(j)$ by the binary digit sum formula. Thus use $\lambda=3+u-1$ and $k=\lfloor s/\lambda\rfloor$. Again $r\le k\le2r$ for large $T$. The comparisons used to prove (6) hold, because $s-\lambda r=rw+O(r)$, $\lambda\le2T$ and $s_2(j)=O(\log(2j))$. The cost $O(k^3\log^2(2k))$ remains $o(k^2T)$ even for $k=O(\sqrt T)$. Consequently the first-range double-sum estimate gives $\exp(-c_1 T/k^2)$ plus an exponentially small endpoint error. Substituting $k\ll1+s/T$ on each piece proves (8).

**Replay scope.** The accompanying *average/average.py* checks the exact pair and run-start means on 29,520 small words, the progression obstruction on 1,629 instances, and the two Taylor valuation formulas with 25,920 coefficient checks. These are tests of the finite identities. The bounds for growing parameters rely on the written proofs.
