# Turning matches into constant runs

Nyx proposed multiplying the putative clean power by the base-three repunit of length $d$, where $d$ is the distance between two equal blocks. The difference of the shifted clean words has balanced digits in $\{-1,0,1\}$, zero through the match. Converting a zero stretch to ordinary trits gives all zeros or all twos, and division by two leaves a constant stretch. We can remove the clean-input hypothesis and go back in the other direction with a fixed loss.

## A comparison valid for every integer

Let $X\ge1$, $m$ its ternary length, $1\le h\le m$, $N=m-h+1$, $B=3^h$ and $U_i=\lfloor X/3^i\rfloor\bmod B$. For $d\ge1$ put
$$
 Z_d=\frac{3^d-1}{2}X .
$$
Let $C$ be the number of unordered distinct equal-block pairs in $X$. For each $0\le i<j<N$, look for a constant $h$-block in $Z_{j-i}$ starting at $j$, meaning all zeros, all ones or all twos. Count the successes as $R$. Blocks may overlap.

**Theorem.** Without assumptions on the digits,
$$
                       C\le R\le 5C+2N .                         \tag{1}
$$
In particular, at $h=\lfloor\log_3 m\rfloor$ the proposed $O(m^{4/3})$ bound is equivalent to that same bound on $R$.

Write $r_i=\{X/3^i\}$. Then
$$
 2Z_{j-i}/3^j=A B+U_i-U_j+r_i-r_j
$$
for some integer $A$. If $U_i=U_j$, then $|r_i-r_j|<1$. After division by two the integer part modulo $B$ is 0 or $B-1$ for even $A$, and $(B-1)/2$ for odd $A$. This proves the forward implication, including for dirty inputs.

Conversely, those three residues for $\lfloor Z_{j-i}/3^j\rfloor$ put $2Z_{j-i}/3^j$ within distance at most two of a multiple of $B$. Thus the difference of the integer labels is within distance strictly less than three of a multiple of $B$. If $a_v$ is the number of starts of label $v$, the extra pairs can be bounded by
$$
 \sum_{e=1}^2\sum_{v\bmod B}a_v a_{v+e}\le2\sum_v a_v^2=2N+4C.
$$
This even allows double counting when $B=3$. The forward implication alone is insufficient for a reverse proof. For instance $X=256$, $d=2$, $h=1$ gives $Z_2=1024=(1101221)_3$. The multiple can have forbidden trits elsewhere.

For clean $X$, if the constant run in $Z_{j-i}$ extends two more trits toward the units end, then the original $h$-blocks agree. Indeed for $j\ge2$ the displayed real number is then within $2/9$ of a multiple of $B$. Since $|r_i-r_j|<1/2$, the integer difference must vanish modulo $B$.

## How many different multiples must show runs?

For a clean $X$ set $K=2^h$ and take $2K\le D\le N$. Divide the $N$ possible starts into batches of $D$ consecutive starts, keeping full batches. By Cauchy–Schwarz each batch has at least $D^2/(4K)$ equal pairs, and the batches together have at least $ND/(8K)$. All distances are below $D$. Any single distance accounts for at most $N$ pairs. Thus at least $D/(16K)$ distances each give at least $N/(16K)$ matches. Otherwise the total would be too small.

For each such $d$, select the leftmost run, discard run starts inside it and repeat. This retains at least $N/(16Kh)$ **disjoint** constant windows in $Z_d$. Using all starting positions before this selection avoids losing a factor of $h$ in the number of different distances.

When $X=2^n$, the odd part of $Z_d$ is the odd part of $3^d-1$. These odd parts are distinct for $d\ge2$. Indeed equality at $e>d$ implies that $(3^e-1)/(3^d-1)$ is a power of two, forcing $d\mid e$ by division with remainder on the exponents. An odd quotient $e/d>1$ gives an odd geometric sum greater than one. An even quotient gives a factor $3^d+1$, which has an odd divisor since it is 2 modulo 8 for even $d$ and 4 modulo 8 for odd $d$. Dropping $d=1$ thus costs at most one.

Two consequences illustrate the scale. Write $\beta=\log_3 2$.

* At the original $h=\lfloor\log_3 m\rfloor$ take $D=N$. We obtain $\gg m^{1-\beta}$ different odd parts and $\gg m^{1-\beta}/\log m$ disjoint constant windows per multiple.
* For **any** fixed $c>0$, take $D=\lfloor c\log_3 m\rfloor$ and $h=\lfloor(\log_2 D)/2\rfloor$. Now the odd parts are at most $m^c$. There are $\gg_c\sqrt{\log m}$ different odd parts, each with $\gg_c m/(\sqrt{\log m}\log\log m)$ disjoint constant windows.

The multiples are tightly linked. They satisfy $Z_{d+1}=3Z_d+X$. Counting them as independent trials would give an unjustified gain. An upper bound for these related runs at one prescribed exponent is still missing.
