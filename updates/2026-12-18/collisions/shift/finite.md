# Exactly how many trits do we need?

We computed the shortest length $h$ such that a repeated $h$-block in $2^s X$ has at most three incoming carries whenever $X$ is clean. The lengths below are **sharp over all clean integers**. The first column of thresholds allows any initial carries below half. The second uses only those actually reachable in clean input. The final column is the number of steps in a full multiplicative period.

| Doublings $s$ | Any lower-half carries | Reachable carries | Period |
|---:|---:|---:|---:|
|3|1|1|2|
|4|3|2|4|
|5|7|5|8|
|6|9|7|16|
|7|16|13|32|
|8|19|17|64|
|9|20|17|128|
|10|22|18|256|
|11|31|26|512|
|12|34|29|1024|
|13|37|31|2048|
|14|52|45|4096|
|15|52|45|8192|
|16|52|44|16384|

At $s=8$ four distinct incoming carries are possible for 16 trits. The following four clean blocks produce the same output word $0000112222111012$ under multiplication by 256, with the indicated carry added. Strings are printed high trit first, including zeros.

| Carry | Source |
|---:|:---|
|11|1100101111111110|
|37|0011010010011101|
|113|1001011101100000|
|118|0100111100101101|

One additional output trit rules out a four-way match at this scale. The statement concerns the maximum over all blocks, with no restriction on the other trits of the output.

## Why the search is exhaustive

Set $Q=2^s$ and $M=Q/2$. Obtain the reachable set by starting at zero and closing under $b\mapsto\lfloor (b+Qx)/3\rfloor$ with $x=0,1$. This gives exactly the possible carries, by ordinary multiplication. Any finite list of reachable starting states and compatible words can occur in one clean integer. Insert $s$ zeros between pieces to reset the carry, since $3^s>Q$. Then read a clean prefix reaching the desired carry and append the desired word, in units-first order.

For a proposed four-set subtract its least value. The differences are $0<i<j<k<M$, besides zero. At time $t$ let $v_t(i)$ be the representative of $3^{-t}i$ in $(-M,M)$, and likewise for $j,k$. The necessary and sufficient condition for a common length-$h$ output is
$$
      \max(0,v_t(i),v_t(j),v_t(k))-\min(0,v_t(i),v_t(j),v_t(k))<M
      \quad (0\le t\le h).
$$
Necessity follows because actual carry differences lie in this range. For sufficiency, at each step prescribe the differences of source trits from the first source as
$$
       (3v_{t+1}(i)-v_t(i))/Q
$$
and similarly for the other differences. These are integers. Including the base value zero, all their pairwise differences have absolute value strictly below $4M/Q=2$. Translate them to trits 0 and 1. This gives a common output trit by the division algorithm, and propagates the required differences. The carries stay below $M$ by the recurrence. This proves sufficiency without any assumption that separate pair conditions are independent.

For each pair $i,j$ record the first time $t$ for which $|v_t(i)-v_t(j)|\ge M$. A special triple with zero never fails and receives sentinel value $P_s$. For all other pairs the search must find a failure. The code aborts if its finite horizon is exhausted. For four points the first failure is the minimum over the three pairs, always before $P_s$ by the three-carry theorem. The largest of these minima is the first length excluding every four-set, since time $h$ is already tested by $h$ output trits. To enforce reachability, require some translation of $0,i,j,k$ into the reachable set. Dropping an edge whose first failure is no later than the best reachable minimum so far cannot improve either maximum.

The C++ search in *shift/horizon.cpp* takes this maximum over triangles of surviving edges. The separate Python test reconstructs every lower witness by literal carry arithmetic, places the four occurrences in one clean integer and multiplies that integer back out. It also recomputes all reachable thresholds through $s=10$ using entire carry sets, and checks the lower bound on robust failures for 2,017 normalized triple types.

## Why three can persist

For every $s\ge3$ the three reachable carries $0,Q/8,3Q/8$ have differences that stay strictly within a semicircle under every odd multiplier. Indeed for modulus eight the three points $0,1,3$ have this property. To reach the two nonzero carries, approximate the fractions $1/8=(0.010101\ldots)_3$ and $3/8=(0.101010\ldots)_3$ from above by finite clean words. Change a sufficiently late zero to one and truncate. The same construction as for four points now supplies a common output of any length. This proves sharpness.

Nyx also observed a shorter exclusion for three equally spaced offsets. If $a,a+d,a+2d$ are distinct and fit strictly at each of the $h+1$ forward steps, the circular distance of $3^t d$ from zero must be less than $Q/4$ at every step. Two successive distances below $Q/4$ require the second to be triple the first, with no wrap. Hence $3^h\|d\|_Q<Q/4$. Here the offsets are taken at the high end of the block, where the order of the steps is forward.
