# Using the leading digits as well

A whole power must pass both the low-digit and the leading-digit tests. Here we combine them while allowing the Fourier frequencies used to detect the leading digits to cluster near short rational grids. The spacing estimate below controls the total weight of these coincidences.

## A reusable implication

Write $\alpha=\log_3 2$, $c=1-\alpha$, $D=\lceil\log_3N\rceil$, and $k=\lfloor p\log_3 N\rfloor$. Let $I$ be any interval of $N$ consecutive nonnegative exponents. Use the tent weight $W$, periodic sets $E_k$ and sums $S_j(m)$ from the interval reduction. In particular $W$ dominates the indicator of $I$. For $q=3^j$, put
$$
 H_{j,\theta}(m)=\frac2N\left|\sum_{b=0}^{N-1}e\big(b(m/q-\theta)\big)\right|^2,
 \quad e(x)=\exp(2\pi i x).
$$
Use a star on a sum over $m\bmod q$ to select $3\nmid m$ for $j>0$, and use $m=0,\ S_0(0)=1$ for $j=0$.

Assume that, uniformly in real $\theta$, the large denominators obey
$$
 \sum_{D<j\le k}\frac{2^{k-j}}{3^k}
 \sum_{m\bmod 3^j}^{*}|S_j(m)|H_{j,\theta}(m)
 \ll N^{f(p)}. \tag{L}
$$
The existing estimate $|S_j(m)|\ll(\sqrt{3.1881})^j$ for starred frequencies follows by the half split and binary tree bound. Then, for any $0\le u\le .028$, the number of entirely clean powers $4^s$ with $s\in I$ is
$$
 \boxed{\ll N^{1-c(p+u)}+N^{f(p)+\alpha u/2}.} \tag{W}
$$
The bound is uniform in the location of the interval. In fact the proof only tests the stated suffix and the leading digits.

## Detecting the leading digits

Set $a=\lfloor u\log_3 N\rfloor$, $M=3^a$. For a clean power, normalize by its largest power of three. The resulting number
$$
 3^{\{2s\alpha\}}=1+\sum_{i\ge1}\epsilon_i3^{-i},\qquad
 \epsilon_i\in\{0,1\},
$$
uses the terminating expansion, padded with zeros. Fixing the first $a$ digits after the point leaves a tail between zero and $1/(2M)$. If only the displayed initial digits are required to be clean, the tail can instead reach $1/M$. We use this larger cover throughout. Taking the base-three logarithm shows that $\{2s\alpha\}$ lies in a union $J$ of at most $2^a$ arcs on the unit circle, each of length $O(1/M)$.

Let $J^+$ be its closed $1/(2M)$-neighborhood. With normalized circle measure form
$$
 K_M(x)=M^{-1}\left|\sum_{b=0}^{M-1}e(bx)\right|^2,
 \qquad P=(\pi^2/4)1_{J^+}*K_M=\sum_{|t|<M}c_t e(tx).
$$
The kernel is nonnegative with integral one. Its sine formula gives $K_M(x)\ge4M/\pi^2$ on $\|x\|\le1/(2M)$, with distance to the nearest integer denoted by $\|\cdot\|$. Hence $P\ge1$ on $J$, and $0\le P\le\pi^2/4$ everywhere. The measure of $J^+$, Parseval and Cauchy–Schwarz give
$$
 |c_t|\le c_0\ll M^{-c},\qquad
 \sum_t |c_t|^2\ll M^{-c},\qquad
 \sum_t |c_t|\ll M^{\alpha/2}.
$$

The count is bounded by $\sum_s W(s)1_{E_k}(s)P(2s\alpha)$, extending the suffix test periodically for negative integers. Expand $P$ and apply Fourier inversion to $1_{E_k}$. Grouping the frequencies by reduced denominator, as in the interval reduction, bounds the count by
$$
 \sum_{|t|<M}|c_t|\sum_{0\le j\le k}\frac{2^{k-j}}{3^k}
 \sum_{m\bmod 3^j}^{*}|S_j(m)|H_{j,2t\alpha}(m).
$$
By (L), $j>D$ contributes at most the second term in (W).

## Spacing near the smaller grids

Let
$$
 \Delta=\alpha-\tfrac12\log_3(3.1881)>.10325,
 \qquad \mu=4.12,\quad \xi=.02.
$$
We use $\|n\alpha\|\gg n^{-\mu}$ for positive integers $n$. This follows from Theorem 1 of Q. Wu and L. Wang, *On the irrationality measure of log 3*, Journal of Number Theory 142 (2014), 264–273, [DOI 10.1016/j.jnt.2014.03.007](https://doi.org/10.1016/j.jnt.2014.03.007). Specifically their linear independence bound concerns $1,\log 2,\log 3$ and gives an exponent $4.1163051+\varepsilon$. Take constant coefficient zero, coefficients $n$ and the negative of the nearest integer to $n\alpha$, and divide by $\log 3$. The finitely many smaller inputs are harmless by irrationality. No explicit onset of their bound is needed.

For $j\le D$, the starred coefficient outside the kernel is
$$
 \frac{2^{k-j}}{3^k}|S_j(m)|\ll (2/3)^k q^{-\Delta}.
$$
The kernel is $O(\min(N,1/(N\|m/q-2t\alpha\|^2)))$, taking the first option at zero. Off a nearest grid point the sum is $O(q^2/N)$, by summing reciprocal squares at spacing $1/q$. We may use the full grid for these upper bounds. Summing over $j\le D$ and $t$ costs
$$
 \ll (2/3)^k N^{1-\Delta}M^{\alpha/2}
 \ll (2/3)^k N M^{-c}
$$
since $q\le3N$ and $(1-\alpha/2)u<\Delta$. At a nearest point with distance above $N^{-1+\xi}$, the kernel is $O(N^{1-2\xi})$. This gives the same final bound since $(1-\alpha/2)u<2\xi$ and $\sum_j q^{-\Delta}$ converges.

At the remaining nearest points, let $B_q$ consist of the frequencies $|t|<M$ with
$$
                     \|2qt\alpha\|\le q N^{-1+\xi}.
$$
Zero is always present. For two distinct members, applying the irrationality bound to $2q|t-t'|$ gives
$$
 |t-t'|\gg (N^{1-\xi}/q^{1+\mu})^{1/\mu}.
$$
When there is only one member, its coefficient costs $O(M^{-c})$. When there are at least two, the count is bounded by twice the interval length divided by the spacing lower bound, and also by $2M$. Thus Cauchy–Schwarz gives in all cases, with $Q=N^{(1-\xi)/(1+\mu)}$,
$$
 \sum_{t\in B_q}|c_t|
 \ll M^{-c}+M^{\alpha/2}
          \min\big(1,(q/Q)^{(1+\mu)/(2\mu)}\big).
$$
Now $(1+\mu)/(2\mu)>\Delta>0$. Summing with weights $q^{-\Delta}$ over powers of three, the second term costs $O(M^{\alpha/2}Q^{-\Delta})$ by two geometric series meeting at $Q$. This is $O(M^{-c})$, since
$$
 (1-\alpha/2)u\le (1-\alpha/2)\cdot.028
 <\Delta\,(1-\xi)/(1+\mu).
$$
Multiplying by the remaining factor $O(N(2/3)^k)$ proves (W).


The script leadnew.py checks the spacing comparisons by rational logarithm bounds.
