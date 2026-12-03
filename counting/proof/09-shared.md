# Coupling three paths through their actual digit differences

This argument uses the telescoping four-digit majorant, with exactly the coefficient list V in higher_cert.py. In the notation of the interval reduction we obtain, uniformly at all depths,
$$
 \|R_d\|_3\ll U^d,\qquad \|T_d\|_3\ll T^d,\qquad
 \|R_d\|_{3/2\mid\mathcal F_l}\ll Z^{d-l}R_l
 \quad(0\le l\le d),
$$
with
$$
            U=2.6881,\qquad T=2.69375,\qquad Z=2.624 .
$$
All equation numbers in this section are local. Here the norm averages over uniform unit slopes, and $\mathcal F_l$ reveals the lowest $l$ slope trits. The constants are absolute. The clean third norm also admits the smaller base $U_*=2.6880$.

The key idea is to follow three input words simultaneously. If their favorable rotations align too often, recording their relative rotations is inexpensive. But these records, together with one of the words and the slope, nearly determine the other two words. Hölder's inequality combines the cost of recording the rotations with the cost of misalignment.

## 1. The two positive sums

Let $P_N(y)=\prod_{j=1}^N 2|\cos(\pi y/3^j)|$. Index four-digit inputs by $-40\le a\le40$. Use two possible sets of nonnegative weights $p_a$.

* For the clean sum use the indicator of $C_4$, and take $L=U$. The initial input ends in 1.
* For the Fourier sum use $p_0=V_0/10^6,\ p_{\pm a}=V_a/(2\cdot10^6)$ for positive $a$, and take $L=T$.

At lengths divisible by four the sum to bound is
$$
       \sum_A p[A] P_N(tA),
$$
where $p[A]$ is the product of the four-digit weights of the signed base-81 word $A$. In the clean version restrict the units trit to 1. The resulting clean sum is exactly $R_N$. The Fourier version dominates $T_N$ up to a fixed constant by telescoping the majorant, expanding the Fourier series, summing the clean word and removing the real offset by the triangle inequality.

In the Fourier case first remove whole low zero digits in base 81. Each costs $16p_0<T^4$, since $P_N(81y)=16P_{N-4}(y)$. Summation over the number removed will therefore be geometric in the third norm, including the all-zero word. For each remaining sum with positive length the first base-81 digit is nonzero. Split into the four possible valuations $e=v_3(A)\in\{0,1,2,3\}$. The clean case has $e=0$. It suffices to prove the bound $O(L^N)$ for each such third norm. Leftover high trits outside complete groups always cost a bounded factor, by fixing the low input and using the product split. For $T_d$ at lengths not divisible by four, apply this observation to the original clean sum with arbitrary offset before majorizing.

## 2. Revealing slope digits

Suppose $i$ input trits have been fixed and the slope is known modulo $3^{i-e}$. Write $Y=tA$, viewed modulo successive powers of 3, and set $x=(Y\bmod3^i)/3^i$. Take a group of $h$ new trits, $q=3^h$, with $i-e\ge h$. Refresh the slope by $3^{i-e}s$ for uniform $s\bmod q$, and add input digit $3^i c$. Then the new ordinary base-$q$ output digit is
$$
       y=(b+(A/3^e)s+v c)\bmod q,\qquad v=t\bmod q ,
$$
where $b$ is a fixed carry determined by the prefix, and $A/3^e\bmod q$ is a known unit. This follows by multiplying the two expansions. The next state is $x'=(x+y)/q$. The product of the new weights is $W_h(x')=\prod_{j=0}^{h-1}2|\cos(\pi 3^j x')|$.

The ordinary transfer appendix checks the following cases. At $t\not\equiv\pm1\bmod81$ use groups of four for both third moments. At $t\equiv\pm(1+81k)\bmod6561$ use groups of eight for both third moments when $1\le k\le80$ and $k\ne27,54$. Each ordinary estimate bounds the conditional norm of the sum of the child weights, including the input coefficients and a positive bounded potential at the child state, by $L^h$ times the parent potential. Conditional Minkowski sums over parents, even though they all use the same fresh slope digits. Iteration pays the potential ratio once. Start after revealing a bounded number of digits, so conditioning on the indicated slope class does not affect any subsequent uniform refresh.

The same reasoning using the four-digit conditional moment of order $3/2$ in the appendix works at every slope in the clean case, at cost $Z^4$. Start from depth $l$, taking boundedly many individual steps at trivial cost if necessary to get through the first four digits. Every low word of positive length ends in 1. At length zero use $R_0=1$. This proves the conditional assertion.

For the remaining third moments we may negate $t$ by evenness. From here on $q=6561$. We need the three classes $v=1,2188,4375$ for both weight choices. Thus $v\equiv1\bmod(q/3)$. Write $c=a+81b'$ for an eight-trit input, with weight $p(c)=p_a p_{b'}$. Each such digit lies between $-3280$ and $3280$ and is unique modulo $q$.

## 3. A local correlation inequality

Use the following parameters.
$$
 \begin{array}{c|c|c|c}
 \text{weights}&v&n&M\\ \hline
 \text{clean}&1&21&2\\
 \text{clean}&2188,4375&21&6\\
 \text{Fourier}&1&18&2\\
 \text{Fourier}&2188,4375&18&6
 \end{array}
$$
Set $p=1+1/(2n)$, $a_*=(p-1)/3$, and $\gamma=p/(1+a_*)=(6n+3)/(6n+1)$. Here $\gamma$ is a local norm exponent, separate from the final counting exponent. The letter $p$ without an argument is an exponent. The weight function is still $p(c)$.

For each choice of weights and slope in the table there is a positive bounded piecewise quadratic function $G$, bounded away from zero. At a state $x$ and rotation $j\bmod q$, put
$$
 u_x(j,c)=\frac{p(c)W_8(x')G(x')}{L^8G(x)},\quad
 x'=\frac{x+((j+vc)\bmod q)}q .
$$
We can increase these entries to strictly positive values for all allowed $c$, by using the convex mixture of endpoint bounds in the certificate below. In what follows use those enlarged entries. Define
$$
 f_x(j)=\left(\sum_c u_x(j,c)^\gamma\right)^{1/\gamma},\qquad
 H_x(j)=q^{-p/2} f_x(j)^{3/2}
                  \left(\sum_z f_x(z)^3\right)^{(p-1)/2}.
$$
The exact check in shared_tight.py, detailed below, gives symmetric upper bounds
$$
 C_\Delta\ge\sup_{x,x'}\sum_j H_x(j)H_{x'}(j+\Delta),
 \qquad M\sum_{\Delta\bmod q}C_\Delta^n<1.                  \tag{1}
$$
Choose a symmetric probability vector $\nu$ with $\nu(\Delta)\ge M C_\Delta^n$, distributing the remaining mass uniformly. It is strictly positive.

For an anchor path at state $x$, give its fresh slope digit and next input digit the joint probability
$$
 \pi_x(j,c)=
 \frac{f_x(j)^3}{\sum_z f_x(z)^3}
 \frac{u_x(j,c)^\gamma}{f_x(j)^\gamma}.
$$
The actual slope digit is the unique $s$ inducing rotation $j$ at that anchor. Since $\gamma(1+a_*)=p$, direct substitution yields
$$
 \sum_c u_x(j,c)^p\pi_x(j,c)^{-a_*}
     = f_x(j)\left(\sum_z f_x(z)^3\right)^{a_*}.
 \tag{2}
$$

## 4. Three copies and the cost of knowing their differences

Fix a common initial input prefix and a common initial slope prefix. Their lengths are $i_0$ and $i_0-e$, with $i_0-e\ge8$. The next groups of eight slope digits are independent uniform digits. All three copies use the same slope. Their rotations $j_i=b_i+(A_i/3^e)s$ differ by fixed offsets during a given refresh, since the three multipliers agree modulo $q$ by the shared initial input prefix. Write $\Delta_{ik}=j_k-j_i\bmod q$. These differences are determined before the refresh and before choosing the current input digits. At later levels they can change.

Assume also that the initial slope prefix determines $r=v_3(t-1)$. Let $N$ be the last processed input depth. Thus $N-i_0$ is divisible by eight. Expand the cube of the normalized continuation sum and average its future slope digits. Each joint path through the three copies has weight
$$
     D=\prod_{\text{steps}}\left(q^{-1}
                            \prod_{i=1}^3u_{x_i}(j_i,c_i)\right).
$$
The sum of these weights dominates the desired conditional third moment divided by $L^{3(N-i_0)}$, up to the bounded endpoint potential ratios. For each choice of anchor $i$ introduce
$$
 B_i=\prod_{\text{steps}}\left(\pi_{x_i}(j_i,c_i)
             \prod_{k\ne i}\frac{\nu(\Delta_{ik})}{M}\right),
$$
where **each** nonanchor contributes its own factor $\nu(\Delta_{ik})/M$, hence two divisors $M$ per step.

**Multiplicity bound.** We have $\sum B_i\le3^{2r}$. Indeed first generate the entire anchor path, including the shared slope digits, by the probabilities $\pi$. Then draw independent discrepancy records for the other two words with probabilities $\nu$ at each step. These are probability distributions, whether or not the resulting records are realizable. Fix the generated data and complete the slope to an integer representative with the known valuation. Higher unspecified slope digits have no influence on outputs through depth $N$, since all inputs have valuation $e$.

For each nonanchor the record fixes the rotation $j$ at every step. Its integer digit difference $y-c$ satisfies
$$
                  y-c\equiv j+(v-1)c\pmod q.
$$
For $v=1$ the right side takes one value. For the other two classes it takes at most three. Each residue allows at most two actual integers because $0\le y<q$ and $|c|\le3280$. Thus at most $M$ choices per step specify the exact digit differences. The low output and input through the starting prefix are fixed, so these differences determine
$$
             Y-A\equiv(t-1)A\pmod{3^N}.
$$
This equation has at most $3^r$ input residues, and each determines a unique word. The per-step factors $1/M$ cancel the choices for lifting differences. The two remaining multiplicities prove the bound.

**Local estimate.** At each triple of states, sum the one-step factors in
$D^p/(B_1 B_2 B_3)^{a_*}$ over all next slope and input digits. The result is at most 1. In detail, summing the input digits by (2) leaves
$$
 \prod_{i<k}\left(\nu(\Delta_{ik})/M\right)^{-2a_*}
   \sum_s\prod_{i=1}^3 H_{x_i}(j_i)^{2/3}.
$$
Hölder over the three pairs bounds the final sum by
$\prod_{i<k}C_{\Delta_{ik}}^{1/3}$, because the shared slope refresh rotates every pair uniformly at its fixed difference. This cancels the prefactor by (1) and $2a_*n=1/3$.

Iterating the local estimate bounds the total sum of the tilted weights by 1. Hölder over full paths gives
$$
 \sum D\le
 \left(\sum\frac{D^p}{(B_1 B_2 B_3)^{a_*}}\right)^{1/p}
 \prod_i\left(\sum B_i\right)^{a_*/p}
 \le 3^{2r(p-1)/p}.                                         \tag{3}
$$
This is the gain from keeping the actual differences. It is used on nonnegative weights and does not assume that a particular complex phase cancels.

## 5. Paying for the initial prefix

For uniform unit slopes the stratum $r=\min(N,v_3(t-1))$ has probability $O(3^{-r})$. Here $N$ denotes the full depth before dropping boundedly many trailing trits. Take $i_0$ the least multiple of eight at least $\max(8,r+1)+e$. Freeze the slope through $i_0-e$ and apply the cube root of (3) after each low input prefix separately, using conditional Minkowski over those prefixes. Up to seven leftover high trits cost only a constant. If the initial segment exceeds the available length, simply bound everything deterministically.

In applying Minkowski, the weight of the entire initial segment, summed over possible prefixes at fixed slope, is $O(3.5^{r})$. For clean inputs, each pair of output children is distinct and has combined weight at most $2\sqrt3<3.5$. For Fourier inputs, the ordinary appendix gives the deterministic four-digit estimate with cost $3.5^4$ for any rotation at these slopes. The normalized argument carries the lower digits in its real offset. Thus the third moment summed over all these strata costs at most a constant times
$$
 L^{3N}\sum_{r\ge0}
 \left(3^{-1+2(p-1)/p}(3.5/L)^3\right)^r .
$$
The geometric base is strictly below 1 even with $L=2.6880$ and $n=18$. The capped case where the entire segment is deterministic obeys the same bound. Combining with the ordinary transfers and the initial zero-digit sum proves all the claims.

## 6. Reproducing the local correlation check

We verify the local correlation inequality (1) of this section using interpolation, implemented in shared_tight.py. The potential is
$$
 G(x)=1-c\min(x,1-x)^2,\qquad c=.201 \text{ for clean weights},\quad
 c=.237 \text{ for Fourier weights}.
$$
Use the mesh $i/48$ for the parent state. For each child index $j$, upper bound
$$
      F_j(x)=W_8((x+j)/6561)G((x+j)/6561)
$$
at mesh points. As in the ordinary appendix, the kinks of every factor are mesh boundaries. Increase the bounds at both ends of each cell by the second derivative interpolation allowance. The script uses a different allowance for each cell and child, taking the larger at any shared endpoint.

More explicitly, propagate bounds $(b_0,b_1,b_2)$ on absolute values of the function and its first two derivatives with respect to $x$. Start with the child potential, bounded by its endpoint maximum since its peak lies on the mesh. Its derivatives are bounded by $1/q,1/q^2$. For the cosine factor at denominator $3^j$ use its endpoint maximum and derivative bounds $2\pi/3^j,2\pi^2/9^j$, rounding up with $\pi<22/7$. Multiply these triples by the ordinary product rule, with upward rounding. Finally use $b_2/(8\cdot48^2)$ as the interpolation allowance.

For a parent state between two endpoints with linear interpolation weights $\lambda_0,\lambda_1$, the numerator of the child weight $u_x$ in the pair proof is bounded by interpolation of these enlarged endpoint values. The parent potential in the denominator is concave on each cell. Hence $u_x$ is dominated by a mixture of the two normalized endpoint upper vectors, with weights proportional to $\lambda_i G(x_i)$, independent of rotation and child. Use that mixture as the positive enlargement in the pair proof.

By convexity, each $f_x(j)^{3/2}$ and $f_x(j)^3$ is dominated by the same mixture of the corresponding endpoint upper bounds. Replace the factor $(\sum f_x^3)^{(p-1)/2}$ in $H_x$ by the largest endpoint bound across the whole mesh. Now $H_x$ too is dominated by the same mixture. The pair correlation is bilinear and nonnegative on the relevant vectors. Therefore the maximum of the enlarged endpoint correlations bounds every pair of states. 

The code evaluates absolute cosines in the first quadrant with a degree-12 upper Taylor polynomial at a rational lower angle, using the lower bound for $\pi$ in transfer.py. It rounds child bounds upwards and parent denominators downwards. In the following arithmetic, use the largest endpoint total as described above.

The function upper_powers bounds a rational base to a positive rational power by an integer on a fixed scale. Every proposed upper endpoint is verified by raising to the denominator power in Python integer arithmetic. First raise the product times the child potential, and separately each four-digit input weight, to $\gamma$. Two successive cyclic sums over the high and low input parts give an upper bound for the numerator of $f_x^\gamma$. They use signed 64-bit integers with an explicit bound on the largest sum. Raising to $3/\gamma=(6n+1)/(2n+1)$, dividing by $(G(x)L^8)^3$ and rounding up gives bounds on $f_x^3$. A final upward power check gives integer upper bounds on $44000 H_x(j)$.

The script computes all circular correlations of these integer arrays exactly by a radix-three number theoretic transform modulo the prime 2147218471. It verifies primality by trial division and checks the transform root has order 6561. The forward transform sums the three transforms obtained by splitting indices modulo 3, weighting the parts by the corresponding powers of the root. Applying the inverse transform to the product at opposite frequencies gives circular correlation by orthogonality. Products are reduced modulo the prime before adding the three terms, so all operations fit signed 64-bit arithmetic. Each true correlation is nonnegative and at most the largest sum of squares by Cauchy–Schwarz. The script checks this bound is below the prime, so the modular residue equals the actual integer. Dividing maxima by $44000^2$ gives the symmetric bounds in (1), and its last inequality is checked by exact integer powers.


**Final change of scale.** The code first computes the bounds at $L_0=2.689$ for clean weights and $L_0=2.693$ for Fourier weights. Passing to $L$ multiplies the vectors $u,f$ by $(L_0/L)^8$ and $H$ by $(L_0/L)^{12p}$. Thus the left side of the mass test in (1) scales by $(L_0/L)^{24np}=(L_0/L)^{24n+12}$. The last assertion of each run verifies the strict mass inequality at the stricter clean target $2.6880$ or the Fourier target $2.69375$.
