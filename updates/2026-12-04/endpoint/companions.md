# How much survival one power can force

Flipping selected clean trits determines a shift of the exponent modulo a suitable period. A uniform estimate counts how many of these shifts are small enough to give other positive exponents.

## A pointwise theorem

Let $X=2^n$ be clean in its lowest $K$ ternary positions. Choose **any** interval $[b,b+H)$ in the upper half of those positions, so $2b\ge K$ and $b+H\le K$. For any real $u\ge2$, at least
$$
 2^{H-120u^2}-1
$$
distinct nonzero even shifts satisfy
$$
 |\Delta|\le 2\cdot3^{K-1}e^{-u}.
$$
In the bottom $K$ digits the shifted power is clean and agrees with $X$ everywhere outside the chosen interval. Negative resulting exponents would mean modular inverses, so use the statement for actual powers when the displacement bound is less than $n$.

In particular put $J=\lfloor\log_3 n\rfloor$ and take
$$
 K=J+\lfloor\sqrt J/40\rfloor,\qquad H=\lfloor J/3\rfloor,\qquad u=\sqrt J/30.
$$
For sufficiently large $n$, cleanliness through these $K$ digits forces at least $2^{0.19J}$ other positive exponents within $n\exp(-0.005\sqrt J)$ meeting the same test. The sign of the shift can vary. The constants emphasize uniformity over **each specified input**. Counting powers in a long interval by itself gives no such control over which digits remain identical.

There is a direct application to the [three windows](../windows/proof.md). Take $k=105$, $s=\lfloor(K-k)/2\rfloor$ and put the movable interval entirely inside $[s+104,2s)$, possible for large $J$. All three windows at $0,s,2s$ stay exactly unchanged. So a wholly clean power really does force many more powers with those three windows clean. The scales reached here are internal, around half the ternary length of the exponent. The resulting shifts need not be $C3^{s-1}(3^h-1)$ with the required common coefficient. At the terminal scale the complete suffix ending at the third window is about twice as long and this displacement estimate is too large.

### Exact conversion

Put $M=3^{K-b}$ and $q=2\cdot3^{b-1}$. By cubing, $2^q=1+3^b W$ for a unit $W$ at 3. For every signed integer $t$,
$$
 2^{n+qt}\equiv X+3^b XWt\pmod {3^K}.
$$
This uses $2b\ge K$. Let $v=(XW)^{-1}\bmod M$. Put $\sigma_i=1$ for a zero and $-1$ for a one at position $b+i$. Flipping a subset $F$ of the allowed trits corresponds exactly to
$$
 t\equiv v\sum_{i\in F}\sigma_i3^i\pmod M.
$$
Distinct subsets give distinct residues, by the distinct resulting digit words. Choose centered representatives. It remains to find many subsets close to zero on the circle, for $\alpha=v/M$.

An elementary bound uses the $H+1$ partial sums. Two are within $1/(H+1)$ around the circle, and their difference in index order is an allowable flip. It also works for scattered permitted positions. To improve that bound for a contiguous interval we exploit tripling.

### Uniform signed subset lemma

For every real $\alpha$, arbitrary signs and $u\ge2$, at least $2^{H-120u^2}$ subsets including the empty one satisfy
$$
 \left\|\alpha\sum_{i\in F}\sigma_i3^i\right\|\le e^{-u}.
$$
Here distance is to the nearest integer. We prove it even for rational or highly structured multipliers.

Set $\delta=e^{-u}$. Choose each position independently with probability $1/2$. The Fourier coefficient at frequency $k$ of the resulting circle distribution has magnitude
$$
 \prod_{i=0}^{H-1}|\cos(\pi k3^i\alpha)|.
$$
Use the tent $f(x)=(1-\|x\|/\delta)_+$. Its Fourier coefficients are nonnegative, sum to 1, have constant term $\delta$, and at nonzero $k$ are at most $1/(\pi^2\delta k^2)$. The tail beyond $\lceil e^{2u}\rceil$ in both directions totals at most $2\delta/\pi^2$. If the expected tent is at least $\delta/4$ we are done. Otherwise some $1\le k\le\lceil e^{2u}\rceil$ has product at least $\delta/2$.

Fewer than $4u$ positions have $\|k3^i\alpha\|\ge1/4$, since each costs a factor at most $1/\sqrt2$. Discard them. On each of the at most $5u$ remaining consecutive runs write $k3^i\alpha=a_i+\eta_i$ with $a_i$ integral and $|\eta_i|<1/4$. Inside the run $a_{i+1}=3a_i$ and $\eta_{i+1}=3\eta_i$, since the possible integer discrepancy is strictly less than one.

Drop the last $t=\lceil\log_3(10u e^u)\rceil\le3u$ sites of each run, or the entire run if shorter. The sum of the absolute errors left on that run is less than $3^{-t}$ by geometric decay backwards. Thus if the selected signed integers sum to zero modulo $k$, the total real error after division by $k$ is less than $\delta$. Partition each remaining run into chunks of $m=\lceil\log_3 k\rceil+1\le3u$ consecutive terms, dropping a shorter remainder. So far at most $4u+30u^2$ sites were dropped. Only the retained positions will be used.

We now work exactly modulo $k$. If a divisor $d>1$ of the current modulus divides the first integer of all but fewer than $12\ln d$ chunks, discard the exceptional chunks and divide every remaining integer and the modulus by $d$. A zero sum in the reduced group is sufficient in the original group. Repeat until no such divisor exists or the modulus is 1. At most $12\ln k\le26u$ chunks were dropped altogether, costing at most $78u^2$ more positions.

Let the surviving modulus be $k'$. For any character of order $d>1$, at least $12\ln d$ surviving chunks start at a point on which the character is nontrivial. On such a chunk some phase has distance at least $1/4$ from an integer. Otherwise the nonzero initial distance, at least $1/k$, triples without wrap for $m-1$ steps, impossible. This argument also covers factors of 3 in the modulus.

Thus at most $d$ characters of each order $d$ contribute magnitudes bounded individually by $d^{-12\ln\sqrt2}$. The sum over all nontrivial characters is bounded by
$$
 \sum_{d\ge2}d^{1-12\ln\sqrt2}<1/2,
$$
by the first term and integral test. Fourier inversion gives probability at least $1/(2k')$ for residue zero. The trivial group works too. Since $\log_2(2k')\le4u$, the total loss in free bits is bounded by $108u^2+8u<120u^2$. This proves the lemma and the stated companion theorem.

### Why this still gives no uniform descent

Taking $v=1$ and all signs positive makes every nonempty residue lie in $[1,(M-1)/2]$, so no small negative displacement is possible in that general model. This is a limitation of a sign-independent proof. It does not establish that the special multiplier of a wholly clean power behaves that way.
