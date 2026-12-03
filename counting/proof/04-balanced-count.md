# Balancing the interval estimates

The moment argument below uses the constants
$$
 A=3.1881,\quad U=2.6881,\quad T=2.69375,\quad Z=2.624.
$$
Here $T$ without a subscript is a number. The functions $T_r$ are the offset suprema. On uniform unit slopes write $\mathcal F_l$ for the first $l$ low trits of the slope, trivial at zero. The three estimates we need are
$$
 \|R_d\|_3\ll U^d,\qquad \|T_d\|_3\ll T^d,\qquad
 \mathbb E[R_d^{3/2}\mid\mathcal F_l]^{2/3}\ll Z^{d-l}R_l
 \quad(0\le l\le d).                                                  \tag{5}
$$
The constants are local to this section. Their proofs occupy the technical sections on the majorant, the joint estimate and the finite certificates. Here we derive the two counting exponents from them.

## Counting suffixes alone

Condition on $\mathcal F_l$. Since $T_l$ is measurable there, conditional Hölder with exponents $3/2,3$, then ordinary Hölder with three equal exponents, gives
$$
 \begin{aligned}
 \mathbb E[R_d T_d T_l]
 &\ll Z^{d-l}\mathbb E[R_l T_l\,\mathbb E[T_d^3\mid\mathcal F_l]^{1/3}]\\
 &\ll Z^{d-l}U^l T^{l+d}.
 \end{aligned}
$$
In the second step the third norm of the conditional factor is exactly $\|T_d\|_3$. Thus (4) costs at most a constant times
$$
 F(h,d)=U^l Z^{d-l}T^{d+l}A^f
       =\max(J^h\rho^d,A^h\tau^d),
 \quad J=UT/Z,\quad \rho=ZT/J^2,\quad \tau=UT^2/A^3.
$$
The identity follows by considering $h\le3d$ and $h\ge3d$. The two expressions agree at equality, $A>J$ and $0<\tau<\rho<1$.

Replace $h,d$ in the maximum by $j/2,j-X$ at a bounded cost in the upper estimate, since $h\le(j+1)/2$ and $d\ge j-X-1$. Both resulting exponentials are increasing geometrically in $j$. Set
$$
 b=\frac{\log(3\rho)}{\log(3\sqrt J\rho/2)},\qquad
 \alpha=\log_3 2,\quad c=1-\alpha,\quad \beta=1-cb .
$$
Here $6/5<b<5/4$. At $j=bX$, the first branch is larger and equals $N(2/3)^{bX}=N^\beta$. Taking $k=\lfloor bX\rfloor$ in (1) and summing geometrically gives
$$
           \#(I\cap E_k)\ll N^\beta,\qquad
           \beta=0.549230930794\ldots
$$
uniformly over intervals. This step needs no irrationality estimate. It bounds an entire family of suffixes and allows powers with a 2 elsewhere.

## Counting whole powers

For this step deliberately use fewer low digits. Put $p=6/5,\ k=\lfloor pX\rfloor$. For $D<j\le k$, (3) and (4) work for every real shift. At $j=pX$, the two exponential bounds agree, since $j/2=3(j-X)$. Thus the large-denominator hypothesis (L) in the leading-digit section holds with
$$
 f(p)=\tfrac15\log_3(UT^2).
$$
Indeed the lift factors $(2/3)^{k-j}$ are at most 1 and the level costs increase geometrically up to this last scale. In this paragraph $f(p)$ denotes an exponent, separate from the earlier tail length $f$.

That section proves, for $0\le u\le .028$, the upper bound
$$
 O\left(N^{1-c(p+u)}+N^{f(p)+\alpha u/2}\right)
$$
when the first $\lfloor uX\rfloor$ digits after the leading digit must be clean as well. Choose
$$
 u=\frac{1-cp-f(p)}{1-\alpha/2}=0.023819949902\ldots .
$$
This equates the two powers and gives
$$
 \boxed{\#\{s\in I:4^s\text{ is clean}\}\ll
            N^{1-c(p+u)},\qquad \gamma=1-c(p+u)<0.548324470.}
$$
For powers of 2, odd exponents give units digit 2 and the even exponents correspond to an interval no longer than the original one. Thus the same bound holds. The script balance.py checks all balancing comparisons by outward rational logarithm bounds. We have not evaluated the implied constant.

## Slightly stronger constants

The checks also work at $U_*=2.6880$. Repeating the formulas above with this constant gives
$$
 \beta_*=0.549228180793\ldots,\quad u_*=0.023829843459\ldots,\quad
 \gamma_*=1-c(p+u_*)=0.548320818087\ldots .
$$
This is the intermediate exponent before the refined carry estimates. Both balances are useful. The first leaves a quantified margin for the distribution of further digits, and the second gives a smaller upper bound. We keep unstarred notation for the first choice. The translated targets and progression argument below apply to both choices by the same comparisons in balance.py.
