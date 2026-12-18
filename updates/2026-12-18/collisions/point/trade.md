# More collisions or many twos in a neighboring power

Let $X=2^n$ be clean, meaning its ternary digits belong to $\{0,1\}$. Write $m$ for its ternary length and $1\le h\le m$ for a block length. Take **any** consecutive interval of $N$ starts $j$ in $[0,m-h]$. Write $p_w$ for the proportion of those starts with word $w$ in positions $j$ through $j+h-1$, starting at the units end. Define
$$
 D=2^h\sum_w p_w^2=\frac{2^h}{N^2}(N+2C),
$$
where $C$ counts unordered equal pairs of blocks at distinct starts, including overlaps. Then $D\ge1$. The idea here is to use the size of $D$ for a **single** power to control what happens on doubling it repeatedly.

## A finite bound

Take $k\ge1$, $M=2^k$, $s=\lceil k\log_3 2\rceil<h$, $L=h-s$ and $r=1+v_3(k)$. Let $B$ be the number of twos of $2^{n+k}$ on the union of the intervals $[j+s,j+h)$ over the chosen starts. For $0<z<1$ put
$$
 \lambda=\frac{1+z+\sqrt{(1+z)^2+4(1+z)}}2 .
$$
Then
$$
 \boxed{\displaystyle
 \frac BN\ \ge \frac{L\log(2/\lambda)-r\log(\lambda/(1+z))-\log(2D)}
      {L\log(1/z)} .}                                             \tag{1}
$$
This inequality uses natural logarithms. When $B=0$ we can take $z$ down to zero, obtaining with $\varphi=(1+\sqrt5)/2$
$$
 D\ge \tfrac12(2/\varphi)^L\varphi^{-r}.                         \tag{2}
$$

For example take $h=\lfloor\log_3 m\rfloor$, $N=m-h+1$ and fix $0<\varepsilon<1$. Uniformly for $1\le k\le(1-\varepsilon)\log_2 m$, any two clean powers $2^n,2^{n+k}$ require
$$
 C\ \ge\ m^{2-\log_3 2+(1-k/\log_2 m)\log_3(2/\varphi)-o(1)} ,
 \qquad \log_3(2/\varphi)=0.19291187\ldots .                    \tag{3}
$$
Indeed $r=O(\log h)$ and $L=h(1-k/\log_2 m)+O(1)$. The diagonal term $N$ is negligible. Conversely if $D=\exp(o(h))$, every shift in this entire range has at least $(0.0619-o(1))m$ twos, by (1) at $z=1/10$. The companion chapter on low collision counts strengthens this asymptotic conclusion to $1/4$ for all these shifts and $1/3$ for growing shifts.

## Carry uncertainty at the bottom of a block

For a fixed $h$-word of $X$ split its value as $b+3^s u$ with $0\le b<3^s$. At this start the $L$ output trits in the test are the residue
$$
 (M u+a)\bmod 3^L,\qquad
 a=\left\lfloor M(b+\theta)/3^s\right\rfloor,
 \quad \theta=(X\bmod 3^j)/3^j.
$$
Since $3^s\ge M$, for each $b$ the integer $a$ takes at most two values. We allow both $\lfloor M b/3^s\rfloor$ and its successor. This is the reason for discarding the lowest $s$ trits of each output block.

## A weighted count for fixed carry

For each fixed $a$, sum over the $2^L$ clean words $u$. If $b_a(u)$ counts the twos of $(M u+a)\bmod 3^L$, then
$$
 \sum_u z^{b_a(u)}\le\lambda^L (\lambda/(1+z))^r.              \tag{4}
$$
This extends the project's Fibonacci estimate for two clean products by allowing arbitrary incoming carries and keeping track of output twos.

First fix the set $S$ of output positions containing 2. Subtract $P=\sum_{i\in S}3^i$ from the output. The resulting word $v$ is clean with a forced 1 on $S$, and $v\equiv M u+a-P\pmod {3^L}$. Set $\sigma=(-1)^k$ and $c=(1-\sigma)/2$. The balanced trits in positions $0\le i<L$ of
$$
 (M-\sigma)u+a-P-c(3^L-1)/2
$$
are exactly $d_i=v_i-\sigma u_i-c$. Indeed these differences lie between $-1$ and $1$ and give the claimed residue. Balanced trits use representatives $-1,0,1$ modulo three followed by exact subtraction and division by three.

We have $v_3(M-\sigma)=r$, since $M-\sigma=\sigma((-2)^k-1)$ and cubing an integer congruent to 1 modulo three increases the valuation of its difference from 1 by one. A power prime to three preserves it. Thus $d_i$ depends only on $u$ through position $i-r$. Call $i$ free if $d_i=0$. Each free position outside $S$ allows at most two choices of $u_i$. At most one of them can leave $i+r$ free, when that position is in range. This follows by reducing the change $(M-\sigma)3^i$ modulo $3^{i+r+1}$. A position with $d_i\ne0$ or $i\in S$ allows at most one choice.

To count rigorously, divide the positions into the $r$ chains of step $r$. For each chain give an empty suffix weight vector $(1,1)^T$. To prepend a position to a suffix, multiply the suffix column by
$$
 A_0=\begin{pmatrix}1&1\\1&0\end{pmatrix}\quad(i\notin S),
 \qquad
 A_1=\begin{pmatrix}1&0\\1&0\end{pmatrix}\quad(i\in S).
$$
The first component, used for a free position, always dominates the second. Read positions in ordinary increasing order, keeping the product of the remaining chain weights. The type of each next position is already known when it becomes the first unprocessed member of its chain. The sum of the child weights is at most the parent weight by the preceding choice rules. This proves an upper bound by the product of the initial free weights, without requiring the chains to be independent.

Summing over masks with weight $z^{|S|}$ replaces each matrix by $A_0+zA_1$. Its positive eigenvector $(\lambda/(1+z),1)^T$ with eigenvalue $\lambda$ dominates $(1,1)^T$. This proves (4), also when some chains are empty.

## From the weighted count to collisions

Let $b(w)$ be the minimum cost over the two allowed carries of the word $w$. Equation (4) and the $2^s$ choices below the cut imply
$$
 \sum_{w\ \mathrm{clean}}z^{b(w)}
 \le 2^{s+1}\lambda^L(\lambda/(1+z))^r .
$$
Each actual output two is charged at most $L$ times when summing over starts, so $\sum_w p_w b(w)\le LB/N$. By convexity and Cauchy–Schwarz,
$$
 z^{LB/N}
 \le \left(\sum_w p_w z^{b(w)/2}\right)^2
 \le \frac{D}{2^h}\sum_{w\ \mathrm{clean}} z^{b(w)}.
$$
Taking logarithms proves (1).

## Both powers may contain twos

For arbitrary $X=2^n$, compute $D$ using **all** ternary words and let $A$ count the twos of $X$ in the union of the input intervals $[j,j+h)$. Keep the other definitions, including $B$ and $\lambda$. Then (1) holds after adding the term
$$
 -hH_{\mathrm{binary}}\big(\min(1/2,A/N)\big)
$$
to its numerator. Here $H_{\mathrm{binary}}(p)=-p\log p-(1-p)\log(1-p)$ with zero terms omitted.

Indeed fix the set $U$ of positions of 2 in a source word $w$. Subtract $P_U=\sum_{i\in U}3^i$ to obtain a clean word $b+3^s u$. The output test now uses carry
$$
 \left\lfloor M(b+P_U+\theta)/3^s\right\rfloor.
$$
This has at most two possibilities for each $b,U$. The count (4) applies to either carry, and forgetting the forced input ones can only enlarge the upper bound. Let $b(w)$ again denote the minimum output cost using the two candidate carries. Give each source two weight $t$, with $0<t\le1$. Summing over $U$ gives
$$
 \sum_w t^{|U(w)|} z^{b(w)}
 \le (1+t)^h 2^{s+1}\lambda^L(\lambda/(1+z))^r .
$$
Each input two is charged at most $h$ times, so applying the same convexity and Cauchy–Schwarz argument to the square roots of these weights yields
$$
 t^{hA/N}z^{LB/N}
 \le 2D(1+t)^h(\lambda/2)^L(\lambda/(1+z))^r .
$$
The infimum of $\log(1+t)-(A/N)\log t$ on this range is $H_{\mathrm{binary}}(\min(1/2,A/N))$, as follows by differentiation. This proves the claimed finite extension.

In particular, (3) still holds in the same range of shifts if **each power has $o(m)$ twos**. With all starts, the new entropy cost is $o(h)$ and $LB/N=o(h)$. Take any fixed $z>0$ first, then let $z$ decrease to zero in the limiting exponent, using $\lambda\to\varphi$.

**Scope.** These bounds hold with the exponent fixed. They do not prove that $D$ is small for any hypothetical clean power. Many twos in every nearby power would still allow a single isolated clean power.

**Replay.** Run *point/trade.py* with Python 3 and assertions enabled. It tests (4) coefficient by coefficient before the eigenvalue bound in 52,464 fixed-carry cases. It also checks the weighted collision inequality on 50,466 clean and 47,814 general finite input cases and certifies the numerical constants with rational inequalities. The limiting statements have written proofs.
