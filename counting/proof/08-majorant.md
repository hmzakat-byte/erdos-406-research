# A telescoping Fourier majorant

Our goal here is to remove the real offset from $T_r$ while retaining useful weights. Write $W(x)=\prod_{i=0}^3 w(3^i x)$.

## The polynomial


With $c_j(x)=\cos(2\pi jx)$, use
$$
 g(x)=(-15192c_1(x)-6352c_2(x))/10^6,
 \qquad V(x)=10^{-6}\sum_{j=0}^{40}v_j c_j(x).
$$
The nonnegative integers $v_j$ are the list V in higher_cert.py. Their Fourier weights are $p_0=v_0/10^6$, $p_{\pm j}=v_j/(2\cdot10^6)$ for $1\le j\le40$. In particular $16p_0<T^4$. The certificate checks
$$
               V(x)\ge W(x)\exp(g(x)-g(81x)).
$$
Here is how finite checks imply the continuous inequality. Replace $W$ by either sign of the smooth product $F=16\prod_{i=0}^3\cos(\pi3^i x)$. Both products are 1-periodic and even. On the half-period the second derivative of each difference is bounded by $2\cdot10^6$. Indeed $|V''|\le17(80\pi)^2$, $|F^{(j)}|\le16(40\pi)^j$ for $j=0,1,2$, and $h=g-g(81\,\cdot)$ has $|h|<.044, |h'|<15, |h''|<11000$. Apply the product rule. Linear interpolation on the grid of denominator 131072 therefore loses at most $2\cdot10^6/(8\cdot131072^2)$, less than the checked margins.

Cosines are bounded by reduction to the first quadrant, an integer degree-16 Taylor evaluation, and outward errors detailed in the script. The angle error is below $2\cdot10^{-12}$ using Machin's identity, and the remainder is below $10^{-12}$. For the exponential use the degree-four Taylor polynomial at an upper bound for $h$. On $[-1/20,1/20]$ the omitted tail costs less than $2.8\cdot10^{-9}$ by Taylor’s theorem. The four Horner roundings have total absolute effect less than $5\cdot10^{-12}$, since each introduces at most $10^{-12}$ and subsequent multipliers have magnitude below one. This absolute estimate also covers negative arguments, where rounding upwards at one stage may lower a later stage. The code adds $4\cdot10^{-9}$ to cover both errors.


## Why the exponential factor is useful

For $r=4n$, take $x=(z+tc)/81^n$ and multiply the polynomial inequality at $x,81x,\ldots,81^{n-1}x$. The exponent telescopes to $g(x)-g(81^nx)$, bounded below by $-2\|g\|_\infty$. The product of the $W$'s equals $P_r(z+tc)$. Expand the product of the $V$'s into exponentials with frequencies
$$
 A=\sum_{i=0}^{n-1}a_i81^i,\qquad -40\le a_i\le40,\qquad
 p[A]=\prod_i p_{a_i}.
$$
Sum over $c\in C_r$ before taking absolute values. Each frequency contributes a phase depending on $z$ times a digit sum of magnitude $P_r(At)$. Positivity of the coefficients gives
$$
 T_r(t)\le \exp(2\|g\|_\infty)\sum_A p[A]P_r(At).
$$
The price of the exponential adjustment is paid just once, independent of the number of blocks. The next section controls this last sum and its clean analogue together.
