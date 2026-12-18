# Three possible carries, with a bound on the number of twos

Here is a way of following the collisions of **one word** as we double its value repeatedly. Let $X$ be a nonnegative integer, $s\ge1$, $Q=2^s$ and $Y=QX$. The application is $X=2^n$. Put
$$
 U_i=\left\lfloor X/3^i\right\rfloor\bmod 3^h,
 \quad W_i=\left\lfloor Y/3^i\right\rfloor\bmod 3^h,
 \quad b_i=\left\lfloor Q\{X/3^i\}\right\rfloor .
$$
Here $h\ge1$, $i\ge0$, and $b_i$ is the incoming carry when multiplying by $Q$. It can be read from $Y$ alone as $\lfloor Y/3^i\rfloor\bmod Q$. Two useful identities are
$$
 QU_i+b_i=W_i+3^h b_{i+h},\qquad
 b_{i+t}\equiv 3^{-t}(b_i-(W_i\bmod 3^t))\pmod Q\quad(0\le t\le h).
 \tag{1}
$$
In the second formula $3^{-1}$ is the inverse modulo $Q$.

**The three-carry theorem.** Suppose $X$ has no ternary 2. For any one fixed value of $W_i$, there are at most **three** distinct $b_i$, hence at most three different $U_i$, in each of these regimes.

* $h+1\ge P_s$, where $P_1=1$, $P_2=2$ and $P_s=2^{s-2}$ for $s\ge3$.
* $h\to\infty$ with $s=o((\log h)^{3/2})$, for all sufficiently large $h$. This can be much shorter than a full period.
* $3\le s\le16$ and $h$ meets the exact thresholds in the [finite calculation](shift/finite.md).

The same bound holds for the outgoing carry $b_{i+h}$ since it is in bijection with $b_i$ at fixed $W_i$. The constant three is best possible even for arbitrarily long blocks. This is a result for general clean sources. It makes no claim that an unknown clean power attains the maximum.

**A quantitative converse.** For arbitrary $X$, find three occurrences of the same $W_i$ with different incoming carries. Assume no two of the three carries differ by $Q/2$ and the triple is not special as defined below. In either of the first two regimes the union of the three corresponding $h$-blocks of $X$ contains at least
$$
           \max\{0,\lceil(h-191)/576\rceil\}
$$
twos. The second regime is asymptotic. For disjoint blocks replace 576 by 192. This conclusion needs only the block matches and the carries in $Y$. There is no assumption about trits outside the three blocks. A pair differing by $Q/2$ by itself rules out a globally clean input.

## What three different carries have to look like

A clean source has $\{X/3^i\}<1/2$ for every $i$. Thus the carries lie among $0,\ldots,Q/2-1$. Given a group with equal output word, (1) shows that the original set of carries multiplied by $3^{-t}$ fits in a translate of this same half interval at every $t=0,\ldots,h$. Call such containment strict. In particular no pair is antipodal, meaning separated by exactly half the modulus. Nyx independently found the strict form of the condition and the bound of three for full periods.

Translate the triple and divide out the largest common power of two in its differences, reducing the modulus to $q$. Containment still holds because the circular gaps scale by the same factor. A triple without antipodal points requires $q\ge8$. Write its points as $0,y,x$ with $y$ nonzero even and $x$ odd, so $x$ is the unique point of its parity. This triple is **special** if
$$
                    y\equiv 2x-q/2\pmod q .                    \tag{2}
$$
Equivalently the sum of the differences to the other two points from the unique point of its parity is $q/2$ modulo $q$. Multiplication by any odd residue preserves (2). For a special triple the two directed differences out of that central point, represented in $(-q/2,q/2)$, have the same sign and absolute values summing to $q/2$. This gives strict containment at every step.

There is no four-set with no antipodal points in which every triple is special. Divide the four-set by its common factor after translation. If the parities split three to one, fixing the singleton and one of the opposite parity determines the remaining member of that triple uniquely by (2). If the split is two to two, the two even points force the two odd points to differ by $q/2$. Both cases are impossible.

## A uniform proportion of failed tests

Take a nonspecial triple with no antipodal pair and multiply by a uniformly chosen odd residue $a$ modulo $q$. We show that with probability greater than $1/16$ all three circular gaps are at most $(1/2-1/1024)q$.

Let $S(z)$ be $+1$ on residues strictly between 0 and $q/2$ and $-1$ on those strictly between $q/2$ and $q$. The directed differences around the triple are $x,y-x,-y$. Failure of strict containment is equivalent to all three signs agreeing. Indeed three positive centered differences then sum to $q$, and the negative case reverses their order. Conversely if no gap reaches half the circle then traversing the three points in either order has this property.

Put $M=q/2$ and $\rho=(x-y)/x\bmod q$. Replacing $a$ by $a+M$ flips the two odd signs and preserves the even one. The failure probability is therefore half the probability that $S(u)\ne S(\rho u)$ for uniform odd $u$. Here $\rho\ne1,M-1$, by distinctness and (2).

To bound that discrepancy, write $u=2j+1$, $0\le j<M$. In the normalized discrete Fourier transform on these $M$ indices the first coefficient of $S(2j+1)$ has magnitude
$$
 \frac{2}{M\sin(\pi/M)}\ge 2/\pi .
$$
This follows by summing the first half of a geometric progression and subtracting the second. Multiplying $u$ by $\rho$ permutes the indices by an affine map. Its first coefficient therefore has the magnitude at frequency $\rho^{-1}\bmod M$ of the original sequence. If $\rho\not\equiv\pm1\bmod M$, that frequency has distance at least three from zero. The same formula and $\sin(\pi v/M)\ge2v/M$ for $0\le v\le M/2$ give at most $1/3$. The difference in coefficients is at most twice the mismatch probability, so the mismatch probability is at least $(2/\pi-1/3)/2$. The remaining possibilities $\rho=M+1,q-1$ reverse every sign. The failure probability is therefore at least $(2/\pi-1/3)/4$.

Each pair difference divided by $q$ is uniform on the odd multiples of $1/2^v$ modulo one for some $v\ge2$. The probability of distance less than $\delta$ from $1/2$ is at most $4\delta$. Indeed there are no such values for $2^v\delta\le1$, and otherwise counting odd numerators in the interval gives at most $2^v\delta+1$ among $2^{v-1}$. Removing these cases for the three differences at $\delta=1/1024$ leaves probability at least
$$
 (2/\pi-1/3)/4-12/1024>1/16,
$$
where the last inequality follows from $\pi<22/7$.

## From all multipliers to successive powers of three

The order of 3 modulo $2^v$ is $2^{v-2}$ for $v\ge3$, from $v_2(3^{2^j}-1)=j+2$ for $j\ge1$ by squaring. Its powers and their negatives cover all odd residues, since $-1$ is absent modulo eight. Negation preserves circular gaps. Hence the same robust fraction holds over every full period in either direction. If $h+1\ge P_s$, full periods cover at least half the observations. At least $(h+1)/32$ times have all gaps at most $(1/2-1/1024)q$.

Here is why the shorter asymptotic regime works. Under $s=o((\log h)^{3/2})$, the average of **any additive character** of $3^{-t}\bmod Q$, $0\le t\le h$, differs from its full-period average by $o(1)$ uniformly in the character. Reverse the order of the times to use positive powers. Reduce the character to odd numerator and denominator $2^v$. For $v\le3$ use the bounded period. For $v\ge4$ the full mean is zero by pairing residues differing by half the modulus. For the finite mean use (8) in the [progression argument](average/average.md). An alternative input is Korobov's estimate as stated in [*Digital expansion of exponential sequences*, Lemma 7](https://jtnb.centre-mersenne.org/item/JTNB_2002__14_2_477_0.pdf#page=8) for sums shorter than the period. For longer sums split off full periods, discarding a last piece shorter than $\sqrt h$ or applying the estimate to that piece.

To control the boundary, approximate the **gap condition** by a continuous function. On the two-dimensional torus represent three points by $0,z_1,z_2$. Their largest gap $g$ is continuous, also when points coincide. Use a continuous test equal to one for $g\le1/2-1/1024$, zero for $g\ge1/2-1/1400$, and linear between. Its full-period mean is greater than $1/16$. Approximate it uniformly within $1/400$ by a fixed trigonometric polynomial. Every frequency after substitution is one of the additive characters just handled, including possible constants. The tested average is eventually above $1/32$ uniformly in the starting triple. Therefore at least $(h+1)/32$ times have maximum gap at most $1/2-1/1400$ of the circle. This contradicts strict containment. Together with the four-set argument it proves the bound of three.

## What the failures tell us about the source

At any of those times the three residues $b_{i+t}$ have circular gaps of relative size at most $1/2-1/1400$, since changing the common translation in (1) changes no gap. In the ordinary interval $[0,Q)$ at least one of the three is at least $Q(1/2+1/1400)$, by the gap that crosses zero. Thus $\{X/3^{i+t}\}\ge1/2+1/1400$ at that occurrence. If the first **six** fractional trits were clean, the fraction would be less than $1/2+1/(2\cdot3^6)$, which is smaller. One of the six positions immediately below that cut is a 2.

Omitting $t=0,\ldots,5$ loses at most six times, leaving at least $(h+1)/32-6=(h-191)/32$. A single 2 accounts for at most 18 times, or six for disjoint blocks. Dividing gives the claimed bounds. At short lengths the numeric lower bound can be zero. If all three incoming carries are below $Q/2$, the recurrence $b_{i+t+1}=\lfloor(Qx_{i+t}+b_{i+t})/3\rfloor$ preserves the lower half as long as the input trits $x_{i+t}$ remain clean. A robust failure then forces at least one interior 2 even at short lengths.

## Transferring actual collision counts

Use any common list of $N$ cutting positions $j$ and read blocks **down** from each cut, ending just below $j$. Allow zero padding past the leading digit and take $j\ge h+l$ with $l=\lfloor\log_3(Q/2)\rfloor$. For a word $Z$ let $E_b(Z)=N+2C_b(Z)$ be the sum of squared multiplicities of its length-$b$ words on that list. When the three-carry theorem applies and $X$ is clean,
$$
          \boxed{E_{h+l}(X)/4\le E_h(QX)\le3E_{h+l}(X).}
$$
Indeed, within a common output word there are at most three outgoing carries. With the carry fixed, the fractional tails $\{X/3^j\}$ differ by less than $3^{-h}/Q$. As Nyx observed, a first discrepancy in position $k$ of two clean fractional tails gives distance at least $3^{-k}/2$. Thus the original tails agree through $h+l$. Conversely a common length-$(h+l)$ source prefix restricts the tails to an interval of width at most $3^{-h-l}/2$. Multiplication by $Q$ spans less than three output cells of width $3^{-h}$, meeting at most four cells including endpoints. Apply Cauchy–Schwarz on the joint multiplicities in both directions. This holds even for overlapping positions in a single word.
