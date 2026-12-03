# A stronger bound for each primitive coefficient

The third moment of the offset supremum also improves the bound for individual primitive frequencies. For every translated and unit-dilated target in the earlier proof, including the original target, we have uniformly for $3\nmid m$
$$
                      |S_j(m)|\ll 10^{j/4}.
$$
This argument uses the earlier bound $\|T_d\|_3\ll 2.69375^d$. It requires no improved moment constants.

First, in the binary branching estimate we can also control squared products. Put $g(x)=1+1.4x(1-x)$, $B=5.33$ and $w(x)=2|\cos(\pi x)|$. For any two distinct children $y_i=(x+i)/3$ and $y_l=(x+l)/3$, $0\le i,l<3$,
$$
             w(y_i)^2g(y_i)+w(y_l)^2g(y_l)\le B g(x).
$$
The script primitive_extra.py checks this on the mesh of spacing $1/1024$ with the rational cosine upper bound in transfer.py. The absolute derivative of $w^2g$ is at most $4\pi\cdot1.35+4\cdot1.4$. Thus each tested difference has absolute derivative below 24, and the script allows $24/2048$ for distance to the nearest mesh point. Iteration bounds the sum of squared products on every such tree of depth $d$ by $1.35 B^d$.

In the half split take $h=\lfloor(j+1)/2\rfloor$, $d=\lfloor h/2\rfloor$. Bounded depths can be absorbed into the constant. After the unit dilation has been canceled, write $a$ for the translation. The low input $x$ runs through the compatible clean words of length $d$, so the units $a+x$ share one residue modulo 3. If compatibility is impossible the sum vanishes. Put
$$
       t_x=-mv/(a+x)^2\bmod3^d,\qquad F_x=P_d(mv/(a+x)).
$$
As before $v$ is the half-split character unit. The next $d$ digits contribute at most $T_d(t_x)$ by affine expansion of the reciprocal. A possible remaining digit and the parity factor cost a bounded amount. Therefore
$$
                       |S_j(m)|\ll\sum_x F_x T_d(t_x).
$$
Two congruent slopes imply $(x-x')(2a+x+x')\equiv0\bmod3^d$. The second factor is a unit, so **the slopes are distinct**. Also the map $x\mapsto mv/(a+x)$ preserves the valuation of differences and gives a binary tree for $F_x$, allowing the forced first child. With $A=3.1881$, the two tree bounds give $\sum F_x\ll A^d$, $\sum F_x^2\ll B^d$. Hölder and Cauchy now yield
$$
 |S_j(m)|^3\ll
    \left(\sum_x F_x^{3/2}\right)^2 \sum_x T_d(t_x)^3
 \le \left(\sum_x F_x\right)\left(\sum_x F_x^2\right)
        \sum_{t\bmod 3^d}^{*} T_d(t)^3
 \ll (3AB\cdot 2.69375^3)^d .
$$
The base is below $10^3$, and $d=j/4+O(1)$. This proves the primitive bound.

Consequently the small-grid argument may use
$\Delta=\log_3 2-\tfrac14\log_3 10>.1069$.
With $\xi=.009$, $\mu=4.12$ and every $u\le.0254$, the script checks
$$
 (1-\tfrac12\log_3 2)u<
 \min\{\Delta,2\xi,\Delta(1-\xi-.035\mu)/(1+\mu)\}.
$$
This retains the progression step range $R\le N^{.035}$, $3\nmid R$, at these leading depths whenever the corresponding large-denominator estimate holds.
