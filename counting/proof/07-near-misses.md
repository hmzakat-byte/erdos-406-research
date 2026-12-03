# The next digits have a uniform distribution

This section gives a matching lower bound for the two tests at their exact lengths. In fact we can prescribe the next several digits. All examples counted here are genuine powers of four.

Use $X=\log_3 N,\ k=\lfloor6X/5\rfloor,\ a=\lfloor uX\rfloor$, with the exact $u$ of the balancing section. Test the bottom $k+1$ trits for cleanness. At the top require a leading 1 followed by $a$ clean trits. Write $M=3^a$. The exact set of allowed logarithmic mantissas is
$$
 J_a=\bigcup_{b\in C_a}
 [\log_3(1+b/M),\ \log_3(1+(b+1)/M)).
$$
We use the terminating ternary expansion padded by zeros. The logarithm has derivative bounded above and below by positive constants on $[1,3]$, so $|J_a|\asymp D_a=(2/3)^a$.

**Window theorem.** Let $0\le r\le .000003 X$ be an integer. Fix any ternary word of length $r$ immediately above the bottom $k+1$ digits, allowing all three symbols. In every interval of $N$ consecutive nonnegative exponents $s$, the number of $4^s$ passing both tests with this prescribed word is
$$
 \boxed{(1+o(1))\,N(2/3)^k\,|J_a|\,3^{-r}.}
$$
The error is uniform in the interval, the word and $r$. This is an asymptotic result. The guaranteed window grows very slowly, and we have no practical onset estimate. Omitting the $O(\log N)$ exponents where the tested regions could overlap or require padding makes no difference to the result.

## What this implies

At $r=0$ the count is of order $N^\gamma$ for the **exact** exponent from the balancing section. At $r=1$ the three counts are asymptotically equal. In particular one third of the survivors have their first 2, reading from the right starting at position zero, exactly at position $k+1$.

Summing the uniform formula over all clean words shows that the fraction surviving another $r$ digits is $(1+o(1))(2/3)^r$. If $r+1$ is in range, the fraction first failing at position $k+r+1$ is $(1+o(1))(2/3)^r/3$. These statements describe a population of powers. A rare individual can evade every tested position.

Thus a smaller uniform exponent for **the number passing just the original two tests** is impossible. Testing more digits does reduce the count. Nothing here requires the same exponent to be optimal for whole powers.

## Strict savings and a truncated product

We deliberately kept slack in the constants. The same numerical checks give all the moment bounds at $U_*=2.6880$ in place of $U=2.6881$, leaving $T,Z$ unchanged. Keep the original test lengths. The exponent in (L) decreases from $f=f(6/5)$ to
$$
 f-\delta,\qquad \delta=\tfrac15\log_3(U/U_*)>.0000067.
$$
We use this small saving to prove a relative error estimate. The geometric and numerical comparisons, including $.000003\log_3 6<\delta$, are in balance.py.

For $0\le b\le d$ define
$$
 R_d^{[b]}(t)=\sum_{x\in C_d,\ x\equiv1\bmod3}
                      \prod_{i=b+1}^d w(tx/3^i).
$$
We claim $\|R_d^{[b]}\|_3\ll U_*^d$ uniformly in $b$. This follows from the three-path proof later in the note with a different starting depth. In an ordinary slope class start after $b+O(1)$ digits, enough to fix that class and align the groups. The initial cost is $O(2^b)$, and $2<U_*$.

In an exceptional class, after the possible change of sign, let $v=\min(d,v_3(t-1))$. Round $\max(8,b,v+1)$ upwards to a multiple of eight for the initial depth $i_0$, capping at $d$ if necessary. The initial cost is
$$
 O(2^b 3.5^{(v-b)_+})
          \ll U_*^{i_0}(3.5/U_*)^v .
$$
The first $b$ levels still branch but have unit weights. The rest of the initial segment uses the deterministic pair bound. The subsequent paths retain their full input and output prefixes. The multiplicity estimate $3^{2v}$ and the local correlation check are therefore unchanged. The same geometric series over $v$ converges at $U_*$, proving the claim. When the initial depth reaches the end, its deterministic bound already suffices.

## The new denominators

Let $F$ be the suffix event including the prescribed word, periodic modulo $3^{k+r}$. Each member of $E_k$ has precisely one lift to $F$ because powers of four parametrize all the possible extra digits. For reduced denominators $3^j$ with $j\le k$, every normalized Fourier coefficient is therefore $3^{-r}$ times the one for $E_k$. The mean of $1_F$ is $3^{-r}(2/3)^k$.

For $j=k+b,\ 1\le b\le r$, the reduction has the first $b$ prescribed digits above the clean suffix, starting at its low end. Each member again has a unique lift. The primitive sum of the reduced set, denoted by $S_{j,b}$, enters Fourier inversion with coefficient factor $3^{-r-k}$. Relative to the normalization $3^{-j}$ in the shifted mass estimate, the multiplier is $3^{b-r}$.

In the half split at this $j$, the top $b$ digits of the high word are fixed. Their contribution is a phase of modulus one. Summing its remaining $h-b$ clean digits leaves precisely
$$
 \prod_{i=b+1}^{h} w\big((mv/x)/3^i\big)
$$
at low input $x$, where $v$ is now the character unit of the half split. Crucially the modular inverse still uses precision $3^h$. Only the first $b$ weight factors disappear. The theorem window_product in the accompanying Lean file verifies this identity with $n=h-b$ free trits and an arbitrary fixed offset. The usual factor $2^{\ell-h}$ is unchanged.

Take $d=k-\lceil\log_3 N\rceil$, independent of $b$. The shifted mass identity still holds modulo $3^d$ because $j-d\ge\lceil\log_3 N\rceil$. For large $N$, $b\le d$ and $h=3d+b/2+O(1)$. Apply the affine split to the remaining product. The first word now contributes $R_d^{[b]}$. The next two words have lengths $d$ and $\min(d,h-2d)$, and the tail has length at most $b/2+O(1)$. Hölder and the three third norms therefore give, uniformly in the real shift,
$$
 \frac{1}{2\cdot3^j}\sum_m^* H_{j,\theta}(m)|S_{j,b}(m)|
 \ll (U_*T^2)^d A^{b/2}\ll N^{f-\delta}2^b .
$$
Summing with multipliers $3^{b-r}$ costs $O(N^{f-\delta}2^r)$. Including the levels above the small grids through $k$ preserves this bound by the improved (L). The argument works with any tent scale $n\asymp N$, keeping $k,a,r$ fixed and using $\lceil\log_3 n\rceil$ for the grid cut and the definition of $d$. This changes depths by bounded amounts, with constants allowed to depend on the scale comparison.

## Passing from smooth counts to exact intervals

Fix $0<\eta<1/10$. Sandwich $1_{J_a}$ between periodic smooth functions by using inner and outer cutoffs on each component interval and summing. For an inner cutoff take value 1 except within a relative margin $\eta$ of its endpoints, decreasing smoothly to zero inside that margin. For the outer cutoff take value 1 throughout, decreasing smoothly to zero just outside within the same relative margin. Use fixed rescaled smooth profiles between zero and one. The enlarged intervals have bounded overlap since original lengths are comparable and interiors disjoint. Either function has Fourier coefficients $g_t$ satisfying
$$
 g_0=|J_a|(1+O(\eta)),\quad |g_t|\ll D_a,\quad
 \sum |g_t|^2\ll D_a,\quad \sum |g_t|\ll_\eta 2^{a/2}.
$$
Indeed Parseval applied to the derivative gives
$\sum t^2|g_t|^2\ll_\eta M^2D_a$. Use Cauchy–Schwarz with $1+(t/M)^2$ for the last bound. Integrating by parts $j$ times gives
$|g_t|\ll_{\eta,j}D_a(M/|t|)^j$ for $t\ne0$. Hence truncate at $H=\lceil N^{u+.001}\rceil$ with total omitted weight $O_\eta(N^{-3})$ by taking $j=5000$.

For the exponent interval, translated to $[0,N-1]$, put $L=\lfloor\eta N\rfloor$. Convolve the uniform probability on the integers $[0,L-1]$ with the indicator of $[0,N-L]$ for a minorant, or of $[1-L,N-1]$ for a majorant. Their sums are $K=N-L+1$ and $K=N+L-1$ respectively. The magnitudes of the Fourier transforms are bounded by
$$
 \frac{|D_K(x)|^2+|D_L(x)|^2}{2L},
 \qquad D_m(x)=\sum_{j=0}^{m-1}e(jx).
$$
Thus all nonconstant contributions can be bounded by a sum of tent estimates at scales comparable to $N$ for fixed $\eta$. Translation only affects phases.

For either smoothed count, the joint constant term is exactly
$K(2/3)^k3^{-r}g_0$. The contribution from the large denominators at either scale is
$O_\eta(N^{f-\delta}2^r2^{a/2})$. Dividing by $N(2/3)^k3^{-r}D_a$ gives
$$
 O_\eta(6^r N^{-\delta})=o(1)
$$
by the defining balance $f+\alpha u/2=\gamma$. The truncated Fourier tail is negligible even relative to the smallest main term.

For the small denominators use the preceding spacing argument, with every suffix coefficient multiplied by $3^{-r}$. Off-nearest terms and terms outside the narrow window save powers $\Delta$ and $2\xi$ before the coefficient cost. Both exceed $(1-\alpha/2)u$. At the remaining nearest points include $t=0$ for packing. Its term is absent because the joint mean has been removed and the zero numerator is imprimitive for $j>0$. A singleton thus contributes nothing. Otherwise use spacing and the square sum of $g_t$, now over $|t|\le H$. Summing the same two geometric ranges costs, after removing the factor $N(2/3)^k3^{-r}$,
$$
 O_\eta\big((H D_a)^{1/2}N^{-\Delta(1-\xi)/(1+\mu)}\big)
      =o(D_a),
$$
since $(1-\alpha/2)u+.0005<\Delta(1-\xi)/(1+\mu)$.

We obtain upper and lower ratios $1+O(\eta)+o_\eta(1)$ relative to the asserted main term, uniformly in all the stated parameters. First send $N$ to infinity and then $\eta$ to zero. This proves the window theorem.

## At the slightly deeper leading test

The same conclusion holds at $a=\lfloor u_* X\rfloor$ for every fixed $r$, and even for $r\le c' X$ with some absolute $c'>0$. Here the count at $r=0$ is of order $N^{\gamma_*}$. To see this, note that the finitely many comparisons involving $U_*$ are strict. The ordinary clean bounds have strict margins, the special correlation masses scale continuously by the formula in the three-path proof, and the geometric comparisons are strict as well. Thus we can decrease $U_*$ slightly in the large-denominator estimate while keeping the starred test lengths fixed. This gives some saving $\delta'>0$. Choose $c'\log_3 6<\delta'$, decreasing $c'$ if necessary so that $c'\le.000003$. The small-grid slack at $u_*$ is checked separately in balance.py. The proof then goes through verbatim with this smaller window. We claim the explicit window coefficient .000003 only at the unstarred depth.
