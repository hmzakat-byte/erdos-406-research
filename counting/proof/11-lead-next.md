# Recording two rotation differences jointly

This supplement uses the notation and earlier lemmas in the three-path proof, the ordinary transfer appendix, and the interval and leading-digit sections. It replaces the local probability test and keeps the slope classes separate until after the three moments have been combined.

For every interval $I$ of $N$ consecutive nonnegative exponents this gives
$$
 \#\{n\in I:2^n\text{ omits at least one ternary digit}\}
 \ll N^{0.5479308}.
$$
In particular the estimate applies to powers omitting 2. The implied constant is independent of the starting point. The estimate allows an unbounded number of exceptional exponents.

## The joint probability test

Use $q=6561$, $p=1+1/(2n)$, $a_*=(p-1)/3$, and the potentials, enlarged child weights $u_x(j,c)$, norms $f_x$, anchor probabilities $\pi_x$ and vectors $H_x$ from the three-path proof. In particular
$$
 H_x(j)=q^{-p/2}f_x(j)^{3/2}\left(\sum_z f_x(z)^3\right)^{(p-1)/2},
 \qquad
 \sum_c u_x(j,c)^p\pi_x(j,c)^{-a_*}
 = f_x(j)\left(\sum_z f_x(z)^3\right)^{a_*}.
$$
The exact certificate below supplies symmetric bounds
$C_a\ge\sup_{x,x'}\sum_j H_x(j)H_{x'}(j+a)$.
We use the sufficient condition
$$
 \boxed{\qquad M^2\sum_{a,b\bmod q}(C_a C_b C_{b-a})^{2n/3}<1.\qquad} \tag{J}
$$
Indeed if two rotations differ from the first by $a,b$, their mutual difference is fixed to $b-a$. The third correlation constrains the mass assigned to this pair. The new left side is always at most the square of the old test $M\sum_a C_a^n$. Apply Hölder with equal exponents 3 to the three factors
$(C_a^n C_b^n)^{1/3},(C_b^n C_{b-a}^n)^{1/3},(C_{b-a}^n C_a^n)^{1/3}$
and use the bijections between any two difference coordinates.

Define a strictly positive probability law $\nu(a,b)$ by adding a uniform share of the unused mass to each summand in (J), including the factor $M^2$ in each summand. It is invariant under switching the two nonanchors or changing the anchor, since this only permutes the three differences up to signs.

Fix three paths with a common initial input prefix, a common slope prefix, and later shared slope digits. During each refresh the rotations $j_1,j_2,j_3$ move uniformly together with fixed pairwise differences. As before, $D$ has one factor $q^{-1}\prod_i u_{x_i}(j_i,c_i)$ per step. For anchor $i$ and the two other indices $k,l$ now put
$$
 B_i=\prod_{\rm steps}\pi_{x_i}(j_i,c_i)
       \frac{\nu(j_k-j_i,j_l-j_i)}{M^2}.
$$

To bound $\sum B_i$, generate the whole anchor path, including the slope refreshes, using $\pi$. At each step draw one pair of discrepancies from $\nu$, independently across steps. This prescription has total probability one. For each fixed record, each nonanchor has a specified rotation $j$ at every step. If the input digit is $c$ and the output digit is $y$, then
$$
 y-c\equiv j+(v-1)c\pmod q,\qquad v=t\bmod q.
$$
For $v=1$ there are at most $M=2$ possible integer differences because the range has width less than $2q$. For $v=2188,4375$ the difference is fixed modulo $2187$. The Fourier inputs have $-3280\le c\le3280$, giving at most $M=6$ possibilities. **For clean inputs we can take $M=5$** because $0\le c\le3280$ and the integer interval $[-3280,6560]$ has only 9841 members.

Once all integer differences of one nonanchor are specified, the prefix and differences give $Y-A\equiv(t-1)A\pmod {3^N}$ through the last processed depth $N$. As in the three-path proof there are at most $3^r$ possible words, where $r=v_3(t-1)$ is fixed by the initial prefix. The two factors $1/M$ per step pay for all lifts of the two records. Hence each $\sum B_i\le3^{2r}$. No conditional independence between the two nonanchor records is required.

At one step, write $a=j_2-j_1$, $b=j_3-j_1$. All three anchor laws use the same value $\nu(a,b)$. Summing the step factor of $D^p/(B_1B_2B_3)^{a_*}$ over all inputs and the refresh $s$ gives
$$
 \left(\frac{\nu(a,b)}{M^2}\right)^{-3a_*}
 \sum_s\prod_i H_{x_i}(j_i)^{2/3}
 \ \le\
 \left(\frac{\nu(a,b)}{M^2}\right)^{-3a_*}
 (C_a C_b C_{b-a})^{1/3}
 \ \le\ 1 .
$$
The first inequality uses Hölder over the three pairs, and the second follows from $3a_*=1/(2n)$. Iteration and Hölder over paths therefore give the same total bound
$\sum D\le3^{2r(p-1)/p}$ as before. This use of the exact discrepancy relation works on positive weights. It needs no assumption of random complex phases.

## Parameters and arithmetic

Here is the resulting table. Negate the slope when needed before applying the special-class argument. The product $P_N$ is even, and the offset supremum also permits reversal. Negative ordinary slopes are covered by the coefficient reflection symmetries.

| Slopes up to sign modulo 6561 | Clean $U$ | Clean $n,M$ | Fourier $T$ | Fourier $n,M$ |
|---|---:|---:|---:|---:|
| 1 | 2.68563 | 18, 2 | 2.6895 | 15, 2 |
| 2188 or 4375 | 2.68481 | 27, 5 | 2.69000 | 21, 6 |
| Other units | 2.68312 | ordinary | 2.69058 | ordinary |

In the special classes the cost of the initial prefix is paid by the same geometric series. Even $n=15$ and the smallest displayed $L$ satisfy
$3^{-1+2/(2n+1)}(3.5/L)^3<1$.
The sum over low zero input groups in the Fourier majorant still converges because $16p_0<T^4$ in each row.

**Certificate for the first two rows.** Run lead_triangle.py. It uses the same endpoint bounds, interpolation, integer power tests and exact circular correlations as the earlier certificate. The parent mesh is $i/48$, and the potential coefficients are still .201 and .237. At the provisional scales $L_0=2.689$ and $2.693$ the output of the correlation routine is a symmetric integer vector $V$ such that $C_j=V_j/44000^2$ is admissible. Here $V$ denotes a temporary array separate from the Fourier coefficient list.

Put $m=\max_j V_j$, $B=10^{10}$, and
$b_j=\lceil B(V_j/m)^{2n/3}\rceil$.
The exponent is integral in every run. Square the integer whose base-$2^{96}$ digits are the $b_j$ in increasing order from the units place. Its digits are the ordinary convolution since $q B^2<2^{96}$. Multiply each output digit at position $j$ by $b_{j\bmod q}$ and sum. The resulting integer $S$ equals
$\sum_{a,c} b_a b_c b_{a+c}=\sum_{a,b} b_a b_{b-a} b_b$.
Passing from $L_0$ to $L$ scales $H$ by $(L_0/L)^{12p}$. Thus a rigorous upper bound in (J) at the desired scale is
$$
 \frac{M^2 S}{B^3}\left(\frac{m}{44000^2}\right)^{2n}
              (L_0/L)^{48n+24}.
$$
The script checks that this rational number is strictly below one. The displayed decimals are only diagnostics.

**Certificate for the other units.** Run lead_lifts.py. For slopes outside
$\pm\{1,2,26,28\}\bmod81$
the ordinary four-digit calculation suffices with the existing mesh and potential coefficients 203 and 235 in thousandths. For the lifts of $v=2,26,28\bmod81$ use groups of eight, the same potential coefficients, and mesh $i/24$. For lifts of $v=1\bmod81$ outside the special rows use groups of eight, coefficients 201 and 239 in thousandths, and mesh $i/48$. For both eight-digit tests use the local second derivative bounds of the correlation certificate to interpolate child numerators. The parent potential is concave on each cell, so Minkowski interpolates the third norm estimate. For slope $v+81k$ and input $a+81b$ the displacement is
$(v+81k)a+81vb\bmod6561$.
This permits a common first summation over $b$ at all lifts. The upward rounding and integer cube calculation are as in the ordinary transfer appendix. Run the earlier shared_small.py as well for $Z=2.624$ and the deterministic prefix bound.

## Combining the estimates at the same slope

The proof gives $\|1_E R_d\|_3\ll U^d$ and $\|1_E T_d\|_3\ll T^d$ for each row $E$, using the two entries in that row. View slopes as uniform units with as many digits as needed. The row depends only on the first eight trits. In the affine split, all three functions use **the same slope**. Consequently
$$
 \mathbb E[1_E R_d T_d T_l]\ll U^l Z^{d-l}T^{d+l}.
$$
Indeed for $d\ge8$ condition first on the lowest $l'=\max(l,8)$ digits, so $1_E T_l$ is measurable. Use the conditional $3/2$ estimate for $R_d$ and the conditional third moment for $T_d$. The remaining three factors are bounded by ordinary Hölder on $E$. This gives $U^{l'}Z^{d-l'}T^{d+l}$, which differs by a bounded factor. For $d<8$ all the factors are bounded. In particular we may maximize the products row by row even though the largest single entries occur in different rows.

Now apply the interval balance with $A=3.1881$, $\alpha=\log_3 2$, and $c=1-\alpha$. For each row put $J=UT/Z,\ \rho=ZT/J^2,\ \tau=UT^2/A^3$.
Both cost branches increase geometrically with the conductor and $0<\tau<\rho<1$. The suffix-only argument works with the smallest of the three crossing depths
$$
 b=\min_E\frac{\log(3\rho)}{\log(3\sqrt J\,\rho/2)}
    =1.222253315433463\ldots .
$$
At this depth the cost in every row is bounded by the common suffix mean, because every crossing is at or beyond the chosen depth. Thus the suffix-only exponent is $1-cb<0.548902668$.

For whole powers put $p=6/5$, now denoting the suffix depth multiplier. The two branches in each row agree at that depth. Hence the large-denominator bound holds with
$$
 f=\tfrac15\log_3\max_E(UT^2)=\tfrac15\log_3(19.427553641).
$$
The middle row governs both balances. The leading-digit estimate gives
$$
 u=\frac{1-cp-f}{1-\alpha/2}=0.024886603763501\ldots,\qquad
 \gamma=1-c(p+u)=0.547930799301983\ldots.
$$
The translated proof still works because subtracting the known translation in the multiplicity equation leaves the same integer lift counts for the unshifted input. This yields the stated bound for omitting any digit. The sparse-digit corollary with exponent .598 is unchanged. For progressions of step at most $N^{.035}$ prime to 3, take $\xi=.009$ in the nearest-grid split at this $u$. The script lead_balance.py verifies both needed inequalities $(1-\alpha/2)u<2\xi$ and
$(1-\alpha/2)u<\Delta(1-\xi-.035\mu)/(1+\mu)$ by rational logarithm bounds.

## A larger window at the previous test depths

The truncated-weight argument for near misses applies in each row, with the same proof. In particular it retains the multiplicity bound because the prefix is still recorded. At the previous two leading multipliers $0.023819949902\ldots$ and $0.023829843459\ldots$, keep their exact defining values, the suffix multiplier $6/5$, and the previous small-grid estimates. In either case the saving over the previous large-denominator exponent $f_{\rm old}$ satisfies
$$
 f_{\rm old}-f>.00044\log_3 6.
$$
Thus the relative error factor $6^r N^{f-f_{\rm old}}$ tends uniformly to zero for $0\le r\le.00044\log_3 N$. At either of these depths the previous asymptotic for every prescribed next word holds throughout this larger window. At the new deeper leading test the same reasoning gives some positive window rate by the strict margins in all certificates. The displayed .00044 is claimed only for the two previous depths.

For reproduction run the three new Python scripts with assertions and NumPy, beside the existing certificate files. The matching .log files record the output. These are analytic arguments with integer computations. They have not been formalized end to end in Lean.

### Sharpening the window to .00064

We can retain the exact cost of skipping $b$ weight factors. On each slope row $E$,
$$
 \|1_E R_d^{[b]}\|_3\ll 2^b U^{d-b}\quad(0\le b\le d).
$$
Indeed in the ordinary rows this is the cost of $b$ unweighted steps and ordinary transfer thereafter, allowing bounded rounding losses. In an exceptional row write $v$ for the capped valuation of $t-1$ after normalizing the sign. In the earlier truncated-prefix proof the initial cost at depth $i_0=\max(b,v)+O(1)$ is
$$
 O(2^b3.5^{(v-b)_+})\ll
  2^b U^{i_0-b}(3.5/U)^v .
$$
The same multiplicity and geometric summation give the claim. For $l\ge b$ the conditional $3/2$ estimate above depth $l$ also applies with both $R_d,R_l$ truncated, because all removed factors already belong to the fixed prefix. Thus for $l\ge\max(b,8)$ the classwise product bound gains the factor $(2/U)^b$.

At the new conductor $j=k+b$, now take $d=j-\lceil\log_3 N\rceil=d_0+b$, where $d_0=k-\lceil\log_3 N\rceil$. The shifted kernel still has exact mass on every residue class modulo $3^d$. The half split has $h=3d_0+b/2+O(1)$, so $h\le3d+O(1)$ and $l=\min(d,h-2d)=d_0-3b/2+O(1)$. For $b\le.00064\log_3 N$ we have $l\ge\max(b,8)$ for all sufficiently large $N$. A bounded tail changes only the constant. The normalized shifted sum on a row is therefore
$$
 \ll J^h\rho^d(2/U)^b
 \ll N^{f_E}(2\sqrt J\,\rho/U)^b,
 \qquad f_E=\tfrac15\log_3(UT^2).
$$
These comparisons also hold for the comparable tent scales used in smoothing. Summing with multipliers $3^{b-r}$ and dividing by the main term now costs at most
$$
 O_\eta\!\left(N^{f_E-f_{\rm old}}
              (6\sqrt J\,\rho/U)^r\right)
$$
in relative error, where $\eta$ is fixed during smoothing. For each row and each previous depth the certificate checks
$$
 0<.00064\log_3(6\sqrt J\,\rho/U)< f_{\rm old}-f_E.
$$
This proves the same uniform asymptotic through $r\le.00064\log_3N$ at the two previous depths. The improvement uses the larger modulus in the exact kernel mass identity. The primitive Fourier coefficient still carries its original factor $3^{b-r}$.
