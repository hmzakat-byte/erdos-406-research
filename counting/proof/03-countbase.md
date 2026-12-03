# From ternary words to an average over slopes

We give the reduction in detail to indicate where cancellation is used and where absolute values still enter.

## The suffix and its frequencies

Write $C_r=\{\sum_{i=0}^{r-1}b_i3^i:b_i\in\{0,1\}\}$, with $C_0=\{0\}$. For $e(x)=\exp(2\pi i x)$, put
$$
 w(x)=2|\cos(\pi x)|,\qquad
 P_r(y)=\left|\sum_{c\in C_r}e(yc/3^r)\right|
       =\prod_{i=1}^r w(y/3^i).
$$
The equality follows by factoring the independent digit choices. Let
$$
 E_j=\{s\bmod3^j:4^s\bmod3^{j+1}\in C_{j+1}\},\qquad
 S_j(m)=\sum_{s\in E_j}e(ms/3^j).
$$
Cubing $1+3^a u$, for $a\ge1$ and $3\nmid u$, raises the exact valuation of its difference from 1 by one. Thus 4 generates the group of units congruent to 1 modulo 3 at each precision. In particular $E_j$ parametrizes exactly the words ending in 1. It has $2^j$ elements, each with $2^{k-j}$ lifts to $E_k$.

Let $I$ consist of $N$ consecutive nonnegative integers, and take $c_0$ a nearest integer to its midpoint. The tent
$$
 W(s)=2\max(1-|s-c_0|/N,0)
$$
dominates the interval indicator. Its Fourier transform at $m/q-\theta$ has magnitude
$$
 H_{j,\theta}(m)=\frac2N\left|\sum_{u=0}^{N-1}e(u(m/q-\theta))\right|^2,
 \qquad q=3^j,
$$
by expanding the square and counting differences. Write
$$
 M_{j,\theta}=\frac1{2q}\sum_{m\bmod q,\ 3\nmid m}
                          H_{j,\theta}(m)|S_j(m)|\qquad(j\ge1).
$$
Expanding $1_{E_k}$ by finite Fourier inversion, using it periodically also at negative integers, gives
$$
 \#(I\cap E_k)\le 2N(2/3)^k+
           2\sum_{j=1}^k(2/3)^{k-j} M_{j,0}.                         \tag{1}
$$
Here membership of an integer in a residue set always means membership after reduction. Grouping by reduced denominator uses the exact lift identity $S_k(3^{k-j}m)=2^{k-j}S_j(m)$. For the leading-digit argument we also estimate $M_{j,\theta}$ uniformly in the shift $\theta$.

## The half split

For $j\ge1$, put $h=\lfloor(j+1)/2\rfloor,\ \ell=j+1-h$. Define the faithful character $\chi(4^s)=e(s/3^j)$. On the subgroup $1+3^\ell z$ the operation is addition of $z\bmod3^h$, since $2\ell\ge j+1$. Thus
$$
 \chi(1+3^\ell z)=e(vz/3^h)
$$
for a unit $v$ independent of $m$. Write a clean input as $a+3^\ell c$, and factor out the unit $a$. Summing over the high word $c$ first, then taking magnitudes and dropping any unused digit of $a$, gives
$$
 |S_j(m)|\le 2^{\ell-h}
 \sum_{a\in C_h,\ a\equiv1\bmod3}P_h(mv/a).                         \tag{2}
$$
Division by a unit in residue arguments denotes modular inversion. Real offsets below use ordinary division.

We will repeatedly use a bound for binary branching. At each stage allow either two distinct output children among $y_i=(x+i)/3$, $0\le i<3$, with respective weights $w(y_i)$. For $A=3.1881$, the sum of all path weights over $n$ levels is at most $1.214 A^n$ from any $x\in[0,1]$. Indeed put
$$
 g(x)=1+(8160z+1347z^2+99z^3)/10000,\qquad z=x(1-x).
$$
Then $1\le g<1.214$ and the sum of $w(y_i)g(y_i)$ over any pair is at most $Ag(x)$. Iterate and remove $g$ only at the end. The pair check in transfer.py verifies the inequality on a grid of spacing $1/2048$, using Machin's identity and a degree-12 upper cosine sum after reflection. The difference has second derivative of magnitude below 24 on either half of the unit interval, using $|g'|\le1,\ |g''|\le3,\ |(wg)''|\le44$ away from cusps. Linear interpolation therefore costs at most $24/(8\cdot2048^2)$, covered by the exact margin. Inversion times a unit preserves congruence in both directions, so (2) in particular gives $|S_j(m)|\ll(\sqrt A)^j$ on primitive frequencies. The same bound covers the single forced first digit.

## Why averaging is possible even on a shifted interval

Write $X=\log_3N,\ D=\lceil X\rceil,\ d=\max(0,j-D)$. If $j>D$, every class $u\bmod3^d$ has **exactly** the same mass
$$
 \frac1{2q}\sum_{m\equiv u\bmod3^d} H_{j,\theta}(m)=3^{-d}.          \tag{3}
$$
Indeed orthogonality in the expanded square forces the two indices to agree modulo $3^D\ge N$, so they coincide and the shift disappears. For $j\le D$ and zero shift, the total mass on nonzero frequencies is at most 1. Removing complete periods leaves $R=N\bmod q$ terms, and their normalized mass off zero is $R(q-R)/(Nq)$.

Assume $j\le k\le(5/4)X$, so $h\ge2d$. When $d>0$, fix the bottom word $a_0$ of length $d$ in (2) and put
$$
 t=-mv/a_0^2\bmod3^d.
$$
The first $d$ factors give $P_d(ta_0)$ by evenness. Once $i\ge d$ digits have been fixed to an input $a'$, the next word $c$ of any length $r\le d$ contributes $P_r(z+tc)$ with a real shift $z$. Indeed
$$
 mv/(a'+3^i c)\equiv mv/a'+3^i tc\bmod3^{i+r}
$$
since $2i\ge i+r$. The shift is an integer representative of $mv/a'$ divided by $3^i$. The slope is common even though the shifts differ.

Define
$$
 R_d(t)=\sum_{a_0\in C_d,\ a_0\equiv1\bmod3}P_d(ta_0),
 \qquad
 T_r(t)=\sup_{z\in\mathbb R}\sum_{c\in C_r}P_r(z+tc),
$$
and take $R_0=T_0=1$. Write $l=\min(d,h-2d)$, $f=(h-3d)_+$. After the initial word use successive lengths $d,l,f$. Sum backwards, using binary branching for the tail and taking separate offset suprema for the other two blocks. The resulting bound for each $a_0$ depends on $m$ only through its class modulo $3^d$. In (3) change variables from $m$ to $t$ **for each fixed initial word** before summing the initial words. This gives
$$
                  M_{j,\theta}\ll A^f\,\mathbb E[R_d T_d T_l],       \tag{4}
$$
with uniform unit slope modulo $3^d$ and harmless factors $2^{\ell-h}\le2$ and $2/3$. For $d=0$ this statement is used only at zero shift, where it follows from the nonzero mass and binary estimates above.

Equation (4) shows exactly what passes to the global count. The remaining task is to bound moments under the common slope. The separate signed estimate at the end of this note is independent of this reduction.
