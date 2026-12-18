# Preserving the entire collision scale

The preceding switching construction is strongest for shorter blocks. Here a bound at a longer length lets us keep every count at the requested length $h=\lfloor\log_3 m\rfloor$, including the total number of collisions, unchanged. As before $\beta=\log_3 2$, and $E_k$ denotes the sum of squares of the counts of all overlapping $k$-trit words.

**Theorem.** Assume an $m$-trit clean power $X=2^n$. Put $L=\lfloor 3h/2\rfloor$ and let $0<\eta<1-\beta$, $\delta\ge0$, $\eta+\delta<\beta/2$. Suppose
$$
 E_L\le m^{2-3\beta/2+\delta+o(1)} .
$$
Along any such sequence of powers there are at least
$$
 2^{(1/2-(\eta+\delta)/\beta-o(1))m}
$$
different clean integers in distinct odd square classes with all the following properties simultaneously.

* Their bottom $\lceil m/2\rceil+1$ and top $\lfloor\sqrt m\rfloor$ trits agree with $X$.
* For every length through $h+1$ the count of each individual word agrees with $X$. This also holds locally in each of $\lfloor m^\eta\rfloor$ consecutive intervals of almost equal lengths partitioning the editable region.
* The integers have the same residue as $X$ modulo any one prescribed $M=o(m^\eta)$. One can instead preserve simultaneous linear statistics modulo $2^{t_j}$ if $\sum_j 2^{t_j}=o(m^\eta)$.

For example, take $\eta=\delta=\beta/12$. Either $E_L>m^{2-17\beta/12}$ or the construction gives at least $2^{m/3-o(m)}$ distinct odd square classes, while preserving all $h$-block counts. For $\delta=0$, $\eta=\beta/6$ gives the same number of classes and allows $M=2^{\lfloor (\log_2m)/10\rfloor}$. Both examples still permit a single power of two among the constructed integers.

## The choices within one interval

Use the trits in units-first order. In each interval of length $a$ take the directed walk whose vertices are successive $h$-trit words. Each of the $a-h$ edges reads a word of length $h+1$, deleting the first trit of its source and appending the last trit of the edge word. Let $s,t$ be the initial and final vertices. Write $g_v$ for the number of departures from vertex $v$, and $f_v$ for the number appending a one. We count walks with the same edge counts, starting at $s$ and ending at $t$.

For each vertex prescribe the list of trits appended on its successive departures. At each visited $v\ne t$ keep its last departure equal to that in the original walk. There are at least $\binom{g_v}{f_v}/(g_v+1)$ choices for each list, including at the terminal vertex. Every such choice works. Indeed, walking until a needed list is empty can only stop at $t$ by the degree differences. The unused edges would then be balanced at each vertex. If some vertex still had an unused departure, its last departure would be unused, and the next vertex would also have an unused departure by balance. Following these last departures reaches $t$, because their times in the original walk increase strictly until reaching $t$. This contradicts the stopping condition. Distinct lists yield distinct trit strings since the walk recovers the lists as it proceeds.

Write $H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$ with zero terms omitted. The number of bits in the interval's choices is at least
$$
 A-2\cdot2^h\log_2(a+1),\qquad
 A=\sum_{v:g_v>0} g_v H_2(f_v/g_v).
$$
Indeed $\binom{g}{f}\ge 2^{gH_2(f/g)}/(g+1)$ since $f$ is a mode of the binomial distribution with parameter $f/g$, as follows by comparing consecutive masses. Edge counts and the terminal vertex specify the counts of shorter words by taking all starting positions of the edges and appending the remaining starting positions inside the fixed terminal vertex. Boundaries between intervals are preserved since both endpoint words are fixed.

## From longer collisions to choices

Write $W=a-L+1$. Choose a uniformly random start among the $W$ possible starts of length $L$ in the interval and let $H_L$ be the base-two entropy of the resulting word. Then
$$
 W H_L\le Wh+(L-h)A .
$$
By the chain rule the first $h$ trits contribute at most $h$ bits. Each further trit, conditional on its predecessors, has entropy at most its entropy conditional just on the last $h$. The $W$ transitions used for that trit are a subset of the interval's transitions. By concavity of $H_2$, the sum of the unnormalized conditional entropies for a subset cannot exceed $A$. This proves the inequality.

Sum over the $G=\lfloor m^\eta\rfloor$ intervals, writing $a_i,W_i,A_i,H_{L,i}$ for their data and $T=\sum_i W_i\sim m/2$. Choose a uniformly random one of the $T$ starts. The joint distribution of its interval and its length-$L$ word has sum of squares at most $E_L/T^2$, since splitting a word count across intervals and discarding boundary starts can only decrease the sum of squares. Its entropy is at least $\log_2(T^2/E_L)$ by Jensen's inequality for the negative logarithm. The interval index contributes at most $\log_2 G$ bits. Consequently
$$
 \sum_i W_iH_{L,i}\ge T\log_2(T^2/(G E_L)),\qquad
 \sum_i A_i\ge T\,\frac{\log_2(T^2/(G E_L))-h}{L-h}.
$$
The latter fraction is at least $1-2(\eta+\delta)/\beta-o(1)$. The total list loss is $O(G2^h\log m)=o(m)$ because $\eta+\beta<1$. Multiplying the independent interval counts proves the claimed exponent before the congruence correction.

Apply the zero-sum argument of the short-cycle construction to the changes made by the $G$ intervals. Resetting at most $D=M-1$ intervals, or $D=\sum_j(2^{t_j}-1)$ in the simultaneous case, costs at most $D(\log_2(G+1)+\max_i a_i)=o(m)$ bits by recording the discarded interval indices and words. All local histograms are unchanged by resetting an entire interval. The fixed suffix gives distinct odd square classes as in that same construction.

**Check.** The script *amplify/trails.py* verifies the list construction, the histogram conclusions and the finite entropy comparison on binary words by integer arithmetic. The bound concerns counts of equal words. It places no requirement on the distances between the matching positions after reordering.
