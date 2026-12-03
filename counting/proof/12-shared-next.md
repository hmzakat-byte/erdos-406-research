# Encoding exact carry differences with nonuniform probabilities

This refinement combines with the joint triangle test in the preceding note. It sharpens the third moment bounds on the exceptional slopes. We keep the actual integer difference between an output digit and an input digit, allowing different probabilities for the different possible carries. We require no independence assumption about the observed carries.

## What a rotation tells us

Keep the earlier notation $q=6561,\ p=1+1/(2n),\ a_*=(p-1)/3,\ \gamma=p/(1+a_*)$. Write $v$ for the normalized slope modulo $q$, and $m=q/\gcd(q,v-1)$. In the cases below $m$ divides 81. The input digit $c$ lies between $-3280$ and $3280$. The output is $y=(j+vc)\bmod q$ in the usual unsigned representatives. At a known rotation $j$, the label
$$
 \lambda=(r,h),\qquad
 r=c\bmod m,\qquad
 y-c=((j+(v-1)r)\bmod q)+hq
$$
determines the exact difference $y-c$. Here $h\in\{-1,0,1\}$. Choose any strictly positive probability vector $\theta_j$ on labels, depending on $j$ and the fixed parameters alone. One can omit labels for residues $r$ which never occur.

Let $u_x(j,c)$ denote the original enlarged child weight, including the potential ratio and the scale factor. Define
$$
 \widetilde u_x(j,c)
 =u_x(j,c)\,\theta_j(\lambda(j,c))^{-2a_*/p}.
$$
Use $\widetilde u$ in place of $u$ in the definitions of $f,H,\pi$, keeping the original $u$ in the actual path weight $D$. In particular
$$
 f_x(j)^\gamma=\sum_c u_x(j,c)^\gamma
                  \theta_j(\lambda(j,c))^{-2/(6n+1)}.
$$
Keep the triangle test for correlations $C_a$ of the new $H$, now with
$$
                       \sum_{a,b}(C_aC_bC_{b-a})^{2n/3}<1.
$$
As before choose a symmetric probability law $\nu(a,b)$ dominating each summand by distributing unused mass uniformly.

## The decoding and local inequalities

In the anchor weight $B_i$, replace each step by
$$
 \pi_{x_i}(j_i,c_i)\,\nu(j_k-j_i,j_l-j_i)
 \theta_{j_k}(\lambda(j_k,c_k))
 \theta_{j_l}(\lambda(j_l,c_l)).
$$
Given the anchor path and discrepancy records, the nonanchor rotations are known. We can now sample both complete label records with exactly the indicated probabilities. These are auxiliary distributions used to bound path mass. Even labels that turn out to be inconsistent cause no difficulty.

Once the records are fixed, the fixed prefix and the exact integer differences determine $Y-A=(t-1)A\bmod 3^N$ for each nonanchor. At valuation $s=v_3(t-1)$ there are at most $3^s$ possible input words per nonanchor. Hence $\sum B_i\le 3^{2s}$, with no factor per step for the number of possible lifts.

In $D^p/(B_1B_2B_3)^{a_*}$, each path contributes exactly two inverse label factors at every step. They turn its $u^p$ into $\widetilde u^p$. The original local calculation with the new $f,H,\pi$ now gives the upper bound
$$
 \nu(a,b)^{-3a_*}(C_a C_b C_{b-a})^{1/3}\le1
$$
because $3a_*=1/(2n)$. Iteration, Hölder and the initial-prefix valuation sum apply unchanged. The deterministic initial segment still uses the original weights.

## Exact checks

The file shared_next.py imports the interpolation and transform routines from lead_triangle.py. It checks the following parameters. The mesh entry denotes the number of equal subintervals of the parent state interval.

| Normalized slope $v$ | Weights | $n$ | Mesh | Bound |
|---|---|---:|---:|---:|
| 1 | clean | 18 | 64 | 2.68428 |
| 1 | Fourier | 15 | 56 | 2.68814 |
| 2188, 4375 | clean | 27 | 48 | 2.68284 |
| 2188, 4375 | Fourier | 21 | 48 | 2.68814 |
| 730, 5833 | Fourier | 21 | 16 | 2.68814 |

Use the same potential coefficients .201 and .237 and the same endpoint enlargements as in the triangle certificate. Label costs are independent of the parent state, so the interpolation and convexity arguments still apply. The valuation sum still converges with $n\ge15$. For Fourier inputs the initial zero-group bound remains valid since
$$
                  16\cdot 3.26352 < 2.68814^4 .
$$

Here are details of the grouped arithmetic. Temporarily omit the factors from the parent potential and the scale $L$, since those depend only on the parent. Write $c=c_0+81c_1$ with both digits in $[-40,40]$, extending the four-digit weights by zero where necessary. For each endpoint $x$ and output $y$, the integer array $X$ bounds the child numerator raised to $\gamma$ in units $1/C$. The integers $p_1$ bound the corresponding four-digit coefficients raised to $\gamma$ in units $1/B$. For each $j,\lambda$ compute
$$
 Z_{x,j,\lambda}=
 \sum_{c_0\equiv r\bmod m,\ c_1}
 p_1(c_0)p_1(c_1)
 X\!\left(x,\,((j+(v-1)r)\bmod q)+hq+c_0+81c_1\right).
$$
Here $X$ vanishes outside the unsigned output range. Extending by zeros and making the result periodic with period $3q$ gives the same values at all arguments used. Each term with output in range is assigned to exactly its correct label. The script also checks that the sum over labels equals the circular convolution ignoring labels.

Choose $\theta_j(\lambda)$ proportional to $1+\sum_x Z_{x,j,\lambda}$, normalized separately at each $j$. Multiply each part by an upper bound for $\theta^{-2/(6n+1)}$, sum and round upwards. The resulting integer bounds the required tilted sum in units $1/(CB^2)$ before restoring the parent factors. All fractional power bounds are checked by integer powers.

For $v=1$ the correlation vectors use scale $10^7$. The script computes their integer correlations modulo two verified primes and reconstructs each by the Chinese remainder theorem before taking maxima. The product of the primes exceeds $q$ times the largest squared array entry. Explicit bounds keep the signed 64-bit operations in range. The other rows use the earlier single-prime check. The last step is the same integer convolution for the triangle test, with the old multiplicity parameter replaced by 1.

These are estimates of positive path weights. They reduce an upper bound on the number of possible exceptions. They do not imply an exponent cutoff.
