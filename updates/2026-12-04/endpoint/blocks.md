# What the entire power forces inside its digit string

Number ternary positions from the units trit, starting at zero. A block of length $L$ starting at $a$ has value $B_a=\lfloor2^n/3^a\rfloor\bmod3^L$, with leading zeros retained. It must lie inside the ordinary word of length $m=\lfloor n\log_3 2\rfloor+1$.

**Pointwise conclusion.** For each fixed $\epsilon>0$ and each fixed integer $R$, all sufficiently large $n$ satisfy the following. Any two different starting positions of blocks of the same length $L\ge\epsilon n$ in $2^n$ give words differing at more than $R$ positions. The blocks can overlap. In a hypothetical power using only 0 and 1 they must also differ at more than $R$ positions from one another's bitwise complements.

A stronger statement concerns arithmetic relations among several blocks. Fix positive integers $d,t$. There is a $\tau>0$ such that for all sufficiently large $n$ no relation
$$
 \sum_{i=1}^d c_i B_{a_i}=\sum_{j=1}^t b_j3^{e_j}
$$
is possible with integral coefficients of absolute value at most $3^{\tau n}$, nonnegative integer $e_j$, and
$$
 \sum_i c_i3^{-a_i}\ne0.
$$
Zero coefficients are allowed. The last condition removes formal cancellations between overlapping blocks. The claims about two blocks follow with coefficients $1,-1$ for matching and $2,2$ for complements, since twice a clean block plus twice its complement equals $3^L-1$. Each mismatched digit adds at most one signed term. For a further consequence, any fixed number of disjoint blocks of length at least $\epsilon n$ and equal width must have digit columns that affinely span the whole rational coordinate space, even after deleting any bounded number of columns. Otherwise a nonzero affine equation with bounded integral coefficients holds in all remaining columns, since there are finitely many possible digit columns. Summing with ternary weights and clearing the denominator 2 of the repunit gives the forbidden relation. Separation of starting positions by at least $L$ prevents formal cancellation.

### The gap estimate

We use [Schlickewei's p-adic Subspace Theorem, Theorem 1.1 in Evertse's notes](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf). For a full independent system of rational linear forms at each of $\infty,2,3$, integer vectors with the product of all local absolute values bounded by a fixed negative power of their maximum norm lie in finitely many proper rational subspaces. The primitive version suffices. Dividing by the common gcd decreases the norm and cannot increase the product by the product formula.

Take fixed $d,\eta>0$ with $d$ an integer. Let $0\le p_i\le A$, $A\le 2n$, and $H\ge A+\eta n$, all integers. Suppose
$$
 X_i=2^n c_i3^{p_i},\quad 0<|c_i|\le3^{\tau n},\qquad
 0\ne Y\in3^H\mathbb Z,\qquad
 \left|\sum_iX_i-Y\right|\le3^{H-\eta n}.
$$
For $\tau<\eta/(2d)$ this is impossible for all sufficiently large $n$.

Indeed, if an infinite sequence exists, restrict to an infinite subsequence on which the rational span of the vectors of $X_i$'s has minimal dimension $r$. Pick $r$ independent coordinate functions there, calling them $Z_1,\ldots,Z_r$. The sum of the original coordinates is a fixed rational linear form $F(Z)$. At infinity use the $Z_i$ and $F(Z)-Y$. At 2 and 3 use all coordinate forms on $(Z,Y)$. Each $Z_i$ contributes at most $3^{\tau n}$ over the three places. The last coordinate contributes at most $3^{-\eta n}$. Also $|Y|\le2|\sum X_i|$ eventually because the error is $o(|Y|)$. All heights are at most exponential in $n$. Thus the product is bounded by a fixed negative power of the norm.

On an infinite subsequence a fixed rational linear relation holds. Minimality rules out a relation involving only $Z$. Clearing denominators gives $D Y=2^n\sum_i f_i c_i3^{p_i}$ with fixed integers $D\ne0,f_i$. The sum on the right after removing $2^n$ is nonzero and divisible by $3^H$. But its absolute value is $O(3^{A+\tau n})<3^H$. This contradiction is where the exact dyadic endpoint matters.

### Applying the estimate

For example take $\eta=\epsilon/(16(t+1))$ and $\tau=\eta/(10(d+1))$. Suppose the displayed block relation holds. Delete zero coefficients and any vanishing subsum of the formal slopes until none remains. Deleting such terms changes their block sum by an integer multiple of $3^L$ plus an integer of magnitude at most the sum of their absolute coefficients. This follows from the floor formula and cancellation of the unrounded terms. Thus the original sparse right side can still be used, allowing an extra multiple of $3^L$ and an error of size $d3^{\tau n}$.

Let $A$ be the largest remaining starting position, let $a_*$ be the smallest, and put $S=\sum c_i3^{A-a_i}$ over the remaining terms. We have
$$
 |S|\ge 3^{A-a_*}/(2d3^{\tau n})^d .
$$
To see this, order the exponents $p_i=A-a_i$ downwards starting at $A-a_*$. Every nonempty partial sum is a nonzero multiple of its last $3^{p_i}$. Stop at the first gap larger than $\log_3(2d3^{\tau n})$, if any. The tail is smaller than half that multiple in magnitude. If there is no such gap use the final partial sum. Both cases give the bound.

Multiplying the block relation by $3^A$ and restoring the discarded low remainders now gives
$$
 2^n S=3^{A+L}T+\sum_j b_j3^{A+e_j}+E,\qquad
 |E|\le 2d3^{A+\tau n}
$$
for an integer $T$. Split the first $\lfloor L/2\rfloor$ positions into $t+1$ consecutive intervals of lengths differing by at most one. Some interval $[u,v)$ contains no $e_j$, with $v-u\ge 4\eta n$ for large $n$. Set $H=A+v$. All terms at or above this gap give a multiple $Y$ of $3^H$. All remaining terms together are at most $3^{H-\eta n}$ in magnitude.

Finally $2^n\ge3^{a_*+L-1}$, so the lower bound on $|S|$ gives $|2^n S|>3^H$ for large $n$. Hence $Y\ne0$. The gap estimate contradicts the relation.

**Limitation.** This proof does not give a numerical last exception. It expresses genuine restrictions on every sufficiently long power, whatever its alphabet. A binary word can still obey nonrepetition. The companion note on neighbors uses the result to rule out simultaneous long clean intervals in several different powers.
