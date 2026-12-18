# A sharp modular test for equal ternary blocks

Write $B_i=\lfloor X/3^i\rfloor\bmod 3^h$ for the block of length $h$ starting at trit $i$, with positions indexed from zero. Let $R_k=X\bmod 3^k$ and define the distance to the nearest multiple of $m$ by

$$
\|x\|_m=\min(x\bmod m,\ m-(x\bmod m)).
$$

For every clean natural number $X$ and $0\le i<j$, the Lean theorems `aligned_iff` and `modular_iff` give

$$
\begin{aligned}
B_i=B_j
&\iff 2\left|3^{j-i}R_{i+h}-R_{j+h}\right|<3^j\\
&\iff 2\left\|(3^{j-i}-1)X\right\|_{3^{j+h}}<3^j.
\end{aligned}
$$

The blocks may overlap. The special case $X=2^n$ is `power_iff`.

## Why the threshold is sharp

Cleanliness means every trit is 0 or 1. Thus $2R_k<3^k$. The two aligned integers are

$$
3^{j-i}R_{i+h}=3^j B_i+3^{j-i}R_i,\qquad
R_{j+h}=3^j B_j+R_j.
$$

Both residual terms are less than $3^j/2$. When the blocks coincide, the distance is smaller than this threshold. When they differ, the two integer multiples of $3^j$ differ by at least $3^j$, so the distance is larger. The theorem `aligned_of_bounds` needs only the half bounds for $R_i$ and $R_j$.

For the modular form, both aligned integers lie in the lower half of $[0,3^{j+h})$. Their ordinary distance therefore equals their circular distance. Their difference represents $(3^{j-i}-1)X$ modulo $3^{j+h}$.

The theorem `sharp` supplies both neighboring distances for every $j\ge1$. Take $i=0$ and $h=1$. The all-ones number $(3^{j+1}-1)/2$ gives equal trits and distance $(3^j-1)/2$. The shorter number $(3^j-1)/2$ gives unequal trits and distance $(3^j+1)/2$.

## Exact counting and a forbidden-trit certificate

Let $S$ be any finite set of starting positions and $N=|S|$. Count only pairs $i<j$ in $S$ passing the modular inequality. Write $C$ for this count and $m=2^h$. For a clean input, if $n_w$ counts occurrences of the binary word $w$, then `moment` proves

$$
N+2C=\sum_{w\in\{0,1\}^h} n_w^2.
$$

Write $N=mq+r$ with $0\le r<m$. For each integer multiplicity $x$, the inequality $x^2+q(q+1)\ge (2q+1)x$ is tight at $q$ and $q+1$. Summing gives the integer bound and its equivalent strengthened Cauchy form

$$
C\ge m\binom q2+qr,\qquad
N^2+r(m-r)\le m(N+2C).
$$

The minimum over unrestricted word multiplicities is attained when $r$ classes have size $q+1$ and the others have size $q$. The Lean theorems `integer_bound` and `remainder_bound` prove the inequalities. They require no independence assumption on the blocks.

The theorem `local_two` applies to **any** input $X$. If all $i\in S$ satisfy $i+h\le k$ and the modular count violates the strengthened bound, some trit below position $k$ equals 2. Indeed the count depends only on $X\bmod3^k$, so a clean lower segment would already imply the bound. A count meeting the lower bound alone does not certify cleanliness.

## Replay

From this directory run `bash lean.sh /absolute/path/to/built/mathlib-project` with Lean 4.19.0 and matching Mathlib. The script checks `Collision.lean` and compares its 17 axiom reports with `Collision.log`. They use only the standard Lean foundations `propext`, `Quot.sound` and `Classical.choice`.
