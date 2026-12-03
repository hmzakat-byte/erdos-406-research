# A consequence for all three digits

The same method survives an arbitrary translation and a unit dilation of the low-digit set, with the same exponent. This gives information even about powers which already contain a 2.

## Moving the target set

At precision $3^{k+1}$, replace $C_{k+1}$ by $z+B C_{k+1}$ modulo that precision, for any integers $z,B$ with $3\nmid B$. On the input side write $a=z/B$ by modular inversion. For powers $4^s$, the condition modulo 3 fixes at most one permissible low input digit. If none is possible the count is zero. Otherwise the target still has $2^j$ compatible words at level $j$ with the same lift counts as before.

In the half split the input has form $z+B(x+3^\ell y)$. Summing over $y$ gives magnitude $P_h(mv/(a+x))$ since the increment is multiplied by $B$. Only words for which $a+x$ is a unit occur. Inversion still gives two distinct children. The slope for an initial $d$-digit word $x_0$ is $t=-mv/(a+x_0)^2\bmod 3^d$. Its first weight is $P_d(t(a+x_0))$. Again change $m$ to $t$ for each $x_0$ separately. Write the sum of the first weights over compatible prefixes as
$$
 R_{d,a}(t)=\sum_{x_0\in C_d\ \mathrm{compatible}}P_d(t(a+x_0)).
$$
The two later factors still use $T_d,T_l$. Both moment estimates for $R_d$ hold uniformly for this shifted version. Here are the changes to the three-path proof.

* The lowest input digit is prescribed by compatibility. Every $a+x_0$ is a unit, even if the prescribed digit of $x_0$ is zero. Multiplying by a freshly revealed group of slope digits therefore still gives a uniform rotation. The next input group contributes the same translation by the slope times its digit. The fixed shift can change the initial rotation at each node, which was already arbitrary.
* After fixing the same initial input prefix in the three copies, the rotation multipliers $a+x_i$ agree modulo the group size. The local correlation estimate therefore applies unchanged.
* Given the slope, the record of integer digit differences between $Y=t(a+x)$ and the unshifted word $x$ now specifies $(t-1)x+ta$ modulo the full period. Subtract $ta$ to get the same multiplicity bound. The deterministic cost of the initial prefix is unchanged because translation preserves the two distinct children.

Thus the suffix bound holds for every such translated target. The bound on individual primitive frequencies is unchanged as well.

For the leading test one can use any union of at most a constant times $2^{\lfloor uX\rfloor}$ arcs of length $O(3^{-\lfloor uX\rfloor})$ in the logarithmic mantissa. The proof uses only their total covering length and the positive majorant. This permits either leading digit and arbitrary prescribed pairs of allowed trits in the next $\lfloor uX\rfloor$ positions. Indeed after fixing those positions the tail has length at most $3^{-\lfloor uX\rfloor}$, and the logarithm on $[1,3]$ has bounded derivative.

Use the same balancing choice as for whole powers. This gives $u=0.023819949902\ldots$ and an upper bound $O(N^\gamma)$ for passing both tests, uniform in $z,B$. For powers $2^n$, split into the two parities $2^n=L4^s$ with $L=1,2$. At low digits divide the affine target by the unit $L$. At high digits translate the arcs by $-\log_3 L$. Use the original scale $N$ for both intervals, enlarging each interval of $s$ to length $N$ if needed.

## Missing or infrequent digits

For any one forbidden digit the other two digits form $\{a,a+B\}$ with $B=1$ or 2. The low words are therefore one affine target. For powers shorter than the required suffix, where leading zeros could affect a missing-zero test, discard $O(1+\log N)$ small exponents. It follows that
$$
 \#\{n\in I:2^n\text{ omits any one of the three ternary digits}\}
                \ll N^\gamma.
$$
This estimate includes odd exponents when the omitted digit permits them.

More generally, fix one digit and let $r=\lfloor.009\log_3 N\rfloor$. If that digit occurs at most $r$ times in the whole power, it occurs at most that often in the two tested ends together. We may discard $O(1+\log N)$ exponents to make those ends disjoint. Leave the leading digit unrestricted. The number $L'$ of other positions tested is at most $(p+u)X+1$.

For any specified set of at most $r$ positions of the exceptional digit, the low test is contained in one translated and dilated clean set. In the ordinary positions use the two allowed digits $a,a+B$. In the specified positions use the exceptional digit as the base of the translate and set the corresponding clean input bit to zero. Freeing that bit enlarges the test, even if it permits a carry. At the leading end, fixing exceptional digits only decreases the number of arcs relative to the two choices allowed in ordinary positions.

For $x=1/135$, the number of position sets is at most
$$
 \sum_{j\le r}{L'\choose j}\le (1+x)^{L'}x^{-r}.
$$
Multiplying by the two-end bound and summing over the three possible digits gives
$$
 \boxed{\#\{n\in I:\text{some ternary digit occurs at most }
            \lfloor.009\log_3N\rfloor\text{ times in }2^n\}
            \ll N^{0.598}.}
$$
Equivalently, outside that exceptional set each of the three digits occurs more often than the threshold. These are uniform asymptotic estimates. They supply no last possible exceptional exponent.

## Progressions with small steps

The two translated conclusions also hold for $N$ exponents in an arithmetic progression of positive step $R\le N^{.035}$ coprime to 3. To see this, after separating parity the exponent of 4 has step $R'\le R$ coprime to 3. Work in the progression index. The Fourier weights use $R'm/q-2R't\alpha$ in place of $m/q-2t\alpha$, with phases from the starting point of modulus one. Multiplication by $R'$ permutes classes. Hence (3) and the shifted large-denominator estimates remain unchanged, as does the primitive frequency bound.

On the small grids the separation argument now applies to $2R'q|t-t'|$. Replace the transition scale $Q$ in that argument by $(N^{1-\xi}/(R')^\mu)^{1/(1+\mu)}$. The required inequality becomes
$$
 (1-\alpha/2)u<\Delta(1-\xi-.035\mu)/(1+\mu),
$$
which balance.py verifies for the translated choice of $u$. This proves the claim, including the same few small-exponent omissions as above.
