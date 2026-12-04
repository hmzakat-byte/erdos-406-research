# Larger verified intervals at the two required centers

Positions are numbered from zero, starting at the units trit. A clean word has no ternary 2.

## Result

For **every** integer $j\ge46$, either $c=1$ or $2$, and every integer $h$ with $|h|<3^{27}$, the power
$$
 2^{c3^j+h}
$$
has a ternary 2 by position $j+36$. The constant 36 is attained. For $j\ge76$ we can replace 36 by 5.

Each interval contains $2\cdot3^{27}-1=15{,}251{,}194{,}969{,}973$ consecutive exponents. Taking $j=47,c=1$ and adjoining this interval to [our previous verification through $3^{47}$](../earlier/scale46/) gives
$$
 \boxed{0\le n\le3^{47}+3^{27}-1=26{,}588{,}814{,}366{,}583{,}100{,}772{,}773.}
$$
The only clean powers in this range are $2^0,2^2,2^8$. The extension adds $7{,}625{,}597{,}484{,}986$ exponents. The earlier range is a separate input. Its supporting computations start with the [historical verification](../../../verification/) and continue in [scale 45](../earlier/scale45/) and [scale 46](../earlier/scale46/). Replaying the calculations here checks the extension independently of those scans.

## Proof for every large scale

Odd exponents give a units trit 2. For even exponents put $g=-2$, so $g^n=2^n$. Cubing gives
$$
 g^{3^i}\equiv1-3^{i+1}\pmod{3^{i+2}}.
$$
Thus through position $j$ the power agrees with $g^h$. Negative exponents of $g$ are read by modular inversion.

**Offset calculation.** Throughout $-3^{27}<h<3^{27}$, only
$$
 -3,\ -1,\ 0,\ 2,\ 8
$$
can be clean through position 76. Every other nonnegative offset fails by position 72, with equality at $934517084028$. Every other negative offset fails by position 76, with equality at $-1365956390973$.

Here is why the calculation is exhaustive. The first $i$ input trits determine the first $i+1$ output trits. Appending $d\in\{0,1,2\}$ at input position $i$ subtracts $d$ modulo 3 from output position $i+1$, without changing earlier digits. Exactly two children keep that trit clean. Starting at zero, [radius.py](radius.py) generates all $2^{27}$ surviving residues modulo $3^{27}$. Each residue $a$ in the ordinary range has the two representatives $a,a-3^{27}$, excluding the left endpoint when $a=0$. This leaves 268,435,455 signed candidates. The program checks their remaining trits modulo $3^{115}$, reports the five survivors and records the latest first hits. The other offsets were eliminated on the tree. See [radius.log](radius.log).

**Five remaining offsets.** Write $p=3^{j+1},\,y=g^h,\ T=(y-[y]_p)/p$, using the least nonnegative residue modulo $p$. All five have clean lower digits. In the two negative cases the 3-adic expansions of $-1/2,-1/8$ are all ones and alternating ones and zeros respectively, starting with units 1. The block above these $j+1$ trits is congruent to
$$
 T+cyU\pmod p,\qquad U=\log(g)/3.
$$
Indeed $g^{3^j}\equiv1+pU\bmod p^2$ by the exponential series for these $j$. For the first five additional trits it suffices to use $U\equiv332\bmod729$, also obtained by repeated cubing. Here $T=0$ for the nonnegative offsets, $T=-1/2$ for $h=-1$, and $T$ is $-3/8$ or $-1/8$ for $h=-3$ according as $j$ is even or odd. Direct substitution gives the exact first hit.

| Center | Offset | First position for even $j$ | First position for odd $j$ |
|---:|---:|---:|---:|
| 1 | −3 | $j+1$ | $j+5$ |
| 1 | −1 | $j+5$ | $j+5$ |
| 2 | 0 | $j+2$ | $j+2$ |
| 2 | 2 | $j+4$ | $j+4$ |
| 2 | 8 | $j+3$ | $j+3$ |

The unlisted pairs among these five offsets give odd exponents. This completes all $j\ge76$.

## Bridging scales 46 through 75

The second program [bridge.py](bridge.py) enumerates signed offsets again, this time appending balanced digits $-1,0,1$ and using the centered representative and its other allowable translate. It retains all 121,354 offsets clean through position 46. Its direct tests confirm the same five exceptional offsets through 76.

For each retained $h$, let $k$ be the first 2 in $g^h$, capped at 165. If $k\le j$, the hit is inherited. Otherwise the program tests the actual power for every $46\le j<\min(k,76)$. Exactly one center gives an even exponent. All 362,822 direct tests find a 2 by $j+36$. The [log](bridge.log) gives each maximum and an attaining offset. These maxima exceed $j$, so earlier inherited hits cannot raise them. Two cases give the stated endpoint and the sharp lag.

* At $j=47,c=1$ all powers in the new interval fail by position 77. The offset $3{,}956{,}794{,}272{,}231$ needs position 77.
* At $j=49,c=2$ the offset $7{,}602{,}550{,}645{,}356$ first hits at position 85, attaining the uniform lag of 36.

The finite searches use only integer arithmetic. Run `python -B radius.py` and `python -B bridge.py` with assertions enabled and compare with the logs. Either offset tree can independently establish the five-offset reduction at width 77. Only the second program performs the bridge. The argument for infinitely many scales uses the algebra above.

## Beyond the two centers

Take $j\ge76$ and **any** positive integer $c$ prime to 3. Every offset in the same interval is eliminated by position 76 except possibly the five listed ones. Parity leaves at most three. Two useful consequences follow.

**Sparse coefficients.** If $c$ is a sum of at most eleven signed powers of three at arbitrary positions, the entire interval is verified. Indeed for an even exponent with nonnegative exceptional offset the coefficient must be even, so its balanced weight is at most ten by parity. Adding the offset costs at most two further terms. For a negative exceptional offset it costs just one. In both cases the balanced weight of $n$ is at most twelve, excluded by the [signed weight calculation](weights.md). It gives a hit by $j+105$, since $v_3(n-h)=j$. If a coefficient has factors of 3 they can be absorbed into the scale first.

**Most coefficient classes.** For $1\le H\le j+1$ the block test $T+cyU\bmod3^H$ permutes residues as $c$ varies, since $yU$ is a unit. Removing multiples of 3 excludes precisely the outputs with units trit $T\bmod3$, itself clean. Thus for each exceptional offset only $2^{H-1}$ unit classes can pass. Parity selects one lift of each modulo $2\cdot3^H$. Among the $4\cdot3^{H-1}$ coefficient classes prime to 3, the fraction not immediately certified for the **whole interval** by position $j+H$ is at most
$$
 \frac54(2/3)^{H-1}.
$$
This is a union bound. It can leave individual coefficients unresolved.

The intervals are still separated by large gaps. In particular these results give no universal cutoff.
