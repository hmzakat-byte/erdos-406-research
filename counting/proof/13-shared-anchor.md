# Letting the anchor choose the discrepancy law

We can sharpen the clean estimate once more. In the encoding argument, the decoder already has the anchor's entire path before drawing the pair of discrepancies. It therefore knows the anchor state at every step. Allowing the auxiliary distribution to use this information avoids maximizing over that state.

Keep the definitions of $\theta,\widetilde u,f,H,\pi$ from the nonuniform carry argument. For each parent mesh endpoint $x$, take upper bounds
$$
 C_x(a)\ \ge\ \max_{x'}\sum_j H_x(j)H_{x'}(j+a),
 \qquad C(a)=\max_x C_x(a).
$$
Here both states range over mesh endpoints and the full maximum is symmetric. We test
$$
 \max_x\sum_{a,b}
        \big(C_x(a) C_x(b) C(b-a)\big)^{2n/3}<1.
$$
This permits a separate strictly positive law $\nu_x(a,b)$ dominating the summand at each endpoint. At a triple of endpoints let $a,b$ denote the two differences measured from one of them. Its three factors $C_x(a),C_x(b),C(b-a)$ bound the three actual pair correlations. The same holds when switching the anchor and relabelling the differences. Thus Hölder over the pairs gives
$$
 \sum_s\prod_i H_{x_i}(j_i)^{2/3}
 \le \prod_i \nu_{x_i}(j_k-j_i,j_l-j_i)^{a_*}.
$$
On the right $k,l$ are the two indices different from $i$. Indeed each of the three laws raised to $a_*$ dominates the product of the three actual correlations raised to $1/9$, since $a_*=1/(6n)$.

For an intermediate state use the mixture of the two endpoint laws, with the same weights used to interpolate the enlarged child numerators after dividing by the parent potential. The inequality persists. In detail, $H_x(j)^{2/3}$ is proportional to $f_x(j)$ after replacing the factor from $\sum_z f_x(z)^3$ by its uniform upper bound, as in the mesh certificate. The norm $f_x(j)$ is convex in the enlarged child vector, including the fixed label multipliers. Hence the left side is bounded by the average of the endpoint left sides under independent mixtures at the three states. On the right, concavity of $v^{a_*}$ bounds that average by the product for the mixed laws.

Use the law of the actual anchor state for its discrepancy records in $B_i$. The multiplicity argument is unchanged, because each conditional law is a probability distribution known after generating the anchor. The displayed inequality cancels all three inverse discrepancy factors in the local tilted sum. Iteration gives the previous third moment estimate at the sharper scale.

**Verification.** Run shared_anchor.py with the same dependencies as shared_next.py. For the clean weights and $v=1$ use the same mesh of 64 cells, potential and $n=18$ as in that script. The correlation routine retains the anchor endpoint while maximizing over the other endpoint. It reverses the displacement index after inverse transformation to give $j+a$ on the second vector. Round the normalized $2n/3$ powers upwards in units of $10^{-10}$, as before. For each endpoint multiply the packed integer for its vector by that for the reversed vector, placing index zero first in both. Weight the convolution digits by the global vector at the corresponding displacement modulo $q$. This computes the required upper bound for each endpoint, with the same scale correction as in the triangle test.

For $v=730,5833$, the same script also checks the original nonuniform carry test for clean weights, using 16 cells and $n=21$. Together with the other two exceptional lifts, the clean ordinary bounds excluding these five lifts, and the Fourier bounds, this allows the uniform pair
$$
                        U=2.68284,\qquad T=2.68814.
$$

For clarity, if $x$ is between endpoints $z_0,z_1$ with ordinary linear weights $b_i$, the mixture weights used in this argument are
$$
        \omega_i=b_iG(z_i)\big/\sum_j b_jG(z_j).
$$
The actual parent potential is concave on the cell and is at least the denominator. Enlarging each endpoint numerator by the interpolation allowance therefore dominates the normalized child vector at $x$ by the mixture of the endpoint vectors. Rounding the endpoint denominators down only increases those upper bounds. The same $\omega_i$ work for every rotation and input at that parent. Consequently the mixed law $\sum_i\omega_i\nu_{z_i}$ is fixed as soon as that parent state is known.

For the ordinary classes run extra_plain.py and extra_lifts.py together. The first supplies the clean bound outside the five special lifts and the Fourier bound away from $\pm1\bmod81$. The second supplies the Fourier bound for lifts of $\pm1\bmod81$ outside the original three special lifts, including the two signs of $1459$ and $5104$.
