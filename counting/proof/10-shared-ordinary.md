# Eight-digit transfer away from exact agreement with 1

Put $q=81^2=6561$, $w(x)=2|\cos(\pi x)|$ and
$$
 W(y)=\prod_{j=0}^7w(3^jy).
$$
Let $t\equiv\pm(1+81k)\bmod q$, $1\le k\le80$. The zero lift $k=0$ is excluded. Index each word uniquely modulo $q$ by $c=a+81b$ with $-40\le a,b\le40$. We use either of two independent choices of four-digit weights $p_a$.

* For the clean weights, $p_a=1$ if $a\in C_4$, and zero otherwise. Set $d=201$ and $L=2.69168$.
* For the Fourier majorant, use $p_a=P[a\bmod81]/2000000$, where $P$ is the symmetric list with $P[0]=2V[0]$ and $P[\pm a]=V[a]$ for $1\le a\le40$, indexed cyclically, using V from higher_cert.py. Set $d=237$ and $L=2.699$.

Write $g(x)=1-(d/1000)\min(x,1-x)^2$ on $[0,1]$. For each choice, each $x\in[0,1]$ and $y_i=(x+i)/q$ we have
$$
 \frac1q\sum_{s=0}^{q-1}
 \left(\sum_{a,b}p_a p_b
 W(y_{i(s,a,b)})g(y_{i(s,a,b)})\right)^3
 \le L^{24} g(x)^3,\qquad
 i(s,a,b)=(s+t(a+81b))\bmod q .
$$
Here indices take their least nonnegative representatives. Both potentials have minimum at least .94075 and maximum 1. As in the four-digit argument this costs $L^8$ per full group in third norm, with total potential ratio less than 1.064. The same estimate holds for all translates in the shared uniform rotation.

**Sharper bounds away from two lifts.** If in addition $k\notin\{27,54\}$, the same inequalities hold with $L=2.684$ for clean weights and $L=2.691$ for Fourier weights. To check this, the same certificate records a second maximum of the transfer quantity over those 78 lifts only. Both potentials are unchanged.

## Arithmetic certificate

Run shared_ordinary.py with NumPy and the four-digit proof dependencies, using assertions. The following observations justify the exact checks.

Both coefficient lists are symmetric up to translation. For the clean words use $a\mapsto40-a$, and for the Fourier list use $a\mapsto-a$. Thus reversing the slope only translates the uniform rotation. Replacing $x$ by $1-x$ is also harmless since $y_i$ then becomes $1-y_{q-1-i}$, and both functions on the children are symmetric. It suffices to test the positive lifts on $[0,1/2]$.

For each fixed child index $i$, set $F_i(x)=W(y_i)g(y_i)$. No cosine changes sign in the interior of that half interval, since every zero requires $x$ to be a half-integer. The child potential has no interior kink there either. Differentiating with respect to $x$, and using the sum of angular speeds $\pi\sum_{j=1}^8 3^{-j}<\pi/2$, gives on this interval
$$
 |F_i''|\le256\left((\pi/2)^2+\pi/q+1/q^2\right)<633 .
$$
The bound extends one-sidedly to endpoints. Linear interpolation between neighboring mesh points of spacing $1/192$ loses at most $633/(8\cdot192^2)$. Thus increase every endpoint child value by that amount before testing the inequality there. The positive sum over children and the third norm over rotations then interpolate by the triangle inequality. The right side after cube rooting interpolates in the needed direction since the parent potential is concave on the half interval.

For mesh values the script reflects each absolute cosine into the first quadrant and uses the degree-12 cosine upper polynomial at a rational lower angle. It imports the certified lower bound for $\pi$ from transfer.py. It rounds these factors, their product, the child potential and the interpolation correction upward using integer arithmetic. Since
$$
 (1+81k)(a+81b)\equiv(1+81k)a+81b\pmod q,
$$
one circular sum over $b$ works for all 80 lifts. The second sum over $a$ completes each rotation. Both stages round upward. Array operations use signed 64-bit integers with explicit size bounds. Splitting final values into two base-1024 pieces keeps each sum of monomials of degree three small enough, then Python integers reconstruct the complete sum of cubes exactly. The final comparisons are rational. The printed decimals are only for display.

## Four digits and the shorter conditional moment

There are three accompanying inequalities with $q=81$. Now $W(y)=\prod_{j=0}^3 w(3^jy)$, and a child index is simply $i(s,a)=(s+ta)\bmod81$. With the same definitions of $p_a$ and $g$, each row of the table gives
$$
 \left(\frac1{81}\sum_{s=0}^{80}
 \left(\sum_a p_a W(y_{i(s,a)})g(y_{i(s,a)})\right)^p\right)^{1/p}
 \le L^4 g(x).
$$
Here $p$ denotes the moment order and $t$ is a unit.

| Slopes modulo 81 | Weights | $p$ | $d$ | $L$ |
|---|---|---:|---:|---:|
| Except $\pm1$ | Clean | 3 | 203 | 2.688 |
| Except $\pm1$ | Fourier | 3 | 235 | 2.69375 |
| All | Clean | $3/2$ | 419 | 2.624 |

Run shared_small.py for the exact checks. Here $d\le419$, so the same derivative argument bounds the child second derivative by
$16((\pi/2)^2+\pi/81+1/81^2)<41$.
Interpolate using the correction $41/(8\cdot128^2)$ on a mesh of spacing $1/128$. Use the same reflection symmetries. For the fractional moment, the script bounds each integer numerator to power $3/2$ by one plus the integer square root of its cube. It then squares the mean before the final rational comparison. The potential ratio in this row is at most $4000/(4000-419)<1.118$. This gives the conditional estimate once the slope digits through the first four places are fixed. If fewer are known, use a bounded number of individual steps before starting the four-digit iteration.

The last test in shared_small.py also checks a deterministic upper bound, without the potential or any averaging. In the four-digit Fourier case with $t\equiv1\bmod81$,
$$
 \max_s \sum_a p_a W(y_{i(s,a)})\le 3.5^4.
$$
The same bound holds at the negative slope by reflection. Use the same four-digit interpolation with child potential identically one, taking the maximum among all endpoint upper estimates. Their maximum is below 121.
