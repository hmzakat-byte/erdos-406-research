# How many nearby powers can avoid a ternary 2?

These results concern several powers at once. They allow one isolated exceptional power. Trit positions start at zero on the right, with zero padding above the leading trit. A clean interval contains only 0 and 1.

## A finite restriction that works arbitrarily far out

In **any 50,001 consecutive nonnegative exponents**, at most three powers of two are clean in their lowest **165 trits**. If there are three, exactly one of the two consecutive exponent gaps is 2. The bound of three is attained arbitrarily far out. Indeed, the exponents 0, 2 and 8 can all be translated by a common positive multiple of $2\cdot3^{164}$ while preserving these trits.

The width 165 is optimal for the combined assertion. With 164 trits the verifier finds three survivors at offsets $0,15222,28576$ from

$$
685598783001904999431135195596365659361109127319221825344951120177258184171560.
$$

For these three powers the first occurrences of 2 are at positions 166, 164 and 166 respectively, as one can check directly by modular powering modulo $3^{167}$.

Given a wholly clean power, at most two of its next 50,000 neighbors could avoid 2 in their own lowest 165 trits. Three entirely clean powers in the interval would have a pair $X,4X$. Such a pair requires that $X$ have no adjacent ones, because $4X=X+3X$ adds two clean words without ternary carries.

### Proof by a prefix search

Odd exponents have units trit 2. Take the smallest surviving exponent $n$. Its power $X$ ends in 1. Initially allow every positive even shift $d$ up to the span. For any chosen clean suffix $X_k$ of width $k$ ending in 1, retain just the shifts for which $2^d X_k$ is also clean through width $k$. The search may stop when, together with zero, the shifts satisfy the stated size and gap condition. Every subset still satisfies it.

The code takes working precision $K=300$. It stores $p=2^d\bmod 3^K$ and $v=\lfloor pX_k/3^k\rfloor$. Appending a trit $e$ on the left gives next product trit $(v+pe)\bmod3$, and the next carry is $\lfloor(v+pe)/3\rfloor$. This is exact for $k<K$. The search uses both possible clean digits and fails loudly if precision runs out.

For span 50,000 the check expands 145,775,628 prefixes. The last violating width is 164. For the shorter span 20,000 the check expands 30,458,751 prefixes and gives an optimal width of 149 trits. The program converts one violating suffix into a genuine power using the congruence

$$
4^{3^i}\equiv1+3^{i+1}\pmod {3^{i+2}},
$$

which follows inductively by cubing. Thus adding $3^i$ to the exponent of 4 raises the next trit by one cyclically and preserves all lower trits. A final test uses modular powering.

## A restriction deep inside the words

Fix $0<\varepsilon<\log_3 2$ and take **22 consecutive exponents** $n,\ldots,n+21$. For all sufficiently large $n$, choose any common trit interval of length at least $\varepsilon n$ inside the ordinary expansion of $2^n$.

* At most three of the powers can be clean on that interval. This includes odd shifts. The digits below and above the interval are unrestricted.
* The same conclusion holds if “clean” is relaxed to at most $H$ occurrences of 2, for any fixed $H$ chosen in advance. The threshold can depend on $H$ and $\varepsilon$.
* For three equally spaced exponents in this range at most two can meet the test.

The choice of which powers fail may depend on the interval. A wholly clean power would force at least nineteen of its next twenty-one neighbors to fail the test on every chosen interval, with the failing set allowed to vary.

### An exact graph of the necessary carry transitions

Translate a tuple of shifts so its smallest member is 0, and let its largest member be $b\le21$. Write $X$ for the power at that smallest member. At a cut $k$ put

$$
R_k=\frac{X\bmod 3^k}{3^k},\qquad j=\lfloor 2^b R_k\rfloor .
$$

For every selected shift $a$, this state also determines $\lfloor2^aR_k\rfloor=\lfloor j/2^{b-a}\rfloor$. Read the digits downward. If $z$ is trit $k-1$ of $2^b X$, set $w=3j+z$. Then $w=\lfloor 3\cdot2^b R_k\rfloor$. The next state is $w\bmod2^b$, since $R_{k-1}$ is the fractional part of $3R_k$. The trit just read at shift $a$ is

$$
\left\lfloor\frac{w}{2^{b-a}}\right\rfloor
-3\left\lfloor\frac{j}{2^{b-a}}\right\rfloor.
$$

Try $z=0,1$, keeping the edge only when this formula gives 0 or 1 for every other selected shift. Every starting state is allowed. Thus any simultaneous clean interval gives a walk in this graph, independently of carries entering from outside.

Call a tuple exceptional for this graph test when some strongly connected component has more internal edges than vertices. Otherwise every component with an internal edge is a simple directed cycle, since each of its vertices has at least one outgoing edge inside it. Each walk visits components in a single order without returning. Within each component the digits on the internal edges repeat with a bounded period, including the digits of $X$ itself. Edges between components give at most a bounded number of additional singleton pieces. The bounds depend only on the finite graphs.

### Exhaustive graph check

Of the 210 triples $(0,a,b)$ with $1\le a<b\le21$, exactly the following 20 are exceptional. The designation only means that this graph test alone cannot exclude the tuple.

| $b$ | Exceptional $a$ |
|---:|:---|
| 8 | 2 |
| 9 | 2 |
| 10 | 4 |
| 11 | 9 |
| 13 | 2, 11 |
| 15 | 2 |
| 16 | 2, 12, 14 |
| 17 | 2, 15 |
| 18 | 2, 16 |
| 19 | 2, 17 |
| 20 | 2, 18 |
| 21 | 2, 19 |

No equally spaced triple occurs. Of the 1,330 normalized quadruples, only $(0,2,j,j+2)$ for $16\le j\le19$ have all four triples on this list after translation. Checking their four graphs directly gives no exceptional quadruple among these four. Thus each quadruple contains a subtuple, possibly itself, whose graph has only the simple cycles described above.

The program first strips vertices with no incoming edges, which cannot delete an internal edge of a cyclic component. For speed it represents the vertex set by a bit mask. For a given $z$, the admissibility test at shift $a$ is

$$
3(j\bmod D)+z<2D,\qquad D=2^{b-a}.
$$

This gives a repeating mask. Moving bit $j$ to bit $3j+z$ and folding indices modulo $2^b$ constructs the set of targets. The spreading routine repeatedly halves a chunk width and shifts each upper half away from its lower half until adjacent bits are spaced three positions apart. For the remaining sparse graph the code constructs edges directly and uses two depth-first passes to compute strongly connected components.

### Deducing the interior restriction

Suppose four powers each had at most $H$ twos in the interval. Removing at most $4H$ columns would leave a simultaneous clean stretch of length proportional to $n$. Apply the preceding graph result to a suitable subtuple. Its smallest power $X=2^{n+O(1)}$ would have a periodic piece of length proportional to $n$, with period bounded independently of $n$. Translating by that period would give two equal blocks of length proportional to $n$ at distinct positions. This contradicts the [block nonrepetition theorem](blocks.md). The same proof applies to every triple outside the table. The graph calculation itself is finite and unconditional. The large-exponent conclusion invokes nonrepetition.

## Quantitative strengthening at the leading end

For all sufficiently large $n$, at least nineteen of the 22 powers have

$$
\gg \frac{\log n}{\log\log n}
$$

occurrences of 2 even within their first $\lfloor\varepsilon n\rfloor$ leading trits. Every nonexceptional triple also has at least one member with this many. This separate argument uses a real logarithm bound and does not supply a practical numerical threshold.

Take any quadruple and let $R$ be the total number of twos in these four leading segments. Use the common padded interval of $\lfloor\varepsilon n\rfloor$ columns ending at the very top position of the largest power. The actual word lengths differ by at most 14, so all nonpadding positions in this interval belong to the indicated leading segments. Removing the $R$ bad columns, or fewer, leaves at most $R+1$ clean stretches. For the same graph subtuple throughout, its smallest power $X$ therefore consists in this interval of $O(R+1)$ periodic pieces, bad columns included as singletons. All periods divide the fixed integer $p=(2^{21})!$. Any common multiple of the relevant cycle lengths would do.

Let $k$ be the bottom position of that interval, and $Y=3^k\lfloor X/3^k\rfloor$. Put $C=3^p-1$. In each piece, subtracting the word from its shift by $p$ cancels its interior. At most $2p$ boundary positions remain. It follows that $CY$ is a sum of $O(R+1)$ signed powers of 3 with exponents at least $k$, allowing a fixed factor for digits equal to 2. Converting this sum to balanced ternary cannot increase the number of terms. Indeed, if $v=3q+r$ with $r\in\{-1,0,1\}$, then $|q|+|r|\le|v|$, so a low-to-high carry sweep suffices.

Write

$$
CY=\sum_{i=1}^t \sigma_i3^{d_i},\qquad
D=d_1>d_2>\cdots>d_t\ge k,\qquad \sigma_i=\pm1 .
$$

Here $D=\log_3 X+O_C(1)$, $D-k\gg_\varepsilon n$, and $k>0$ for large $n$. For the first $i$ terms put $S_i=A_i3^{d_i}$. The leading sign is positive, and $3^D/2\le S_i\le 2\cdot3^D$. Hence $A_i$ is positive and $\log A_i=O(1+D-d_i)$. Set $d_{t+1}=k$. The truncation error $0\le X-Y<3^k$ and the geometric tail give

$$
0<\left|\frac{CX}{A_i3^{d_i}}-1\right|\ll_C 3^{d_{i+1}-D}
\quad (1\le i\le t).
$$

The inequality is strict because $3\mid S_i$ but $3\nmid CX$. Apply Matveev's bound for a nonzero product of powers minus one, as stated in [Ddamulira, Luca and Rakotomalala, Theorem 2](https://arxiv.org/pdf/1707.07229). Use the rational bases $2,3,C/A_i$, omitting the last if it equals 1, with exponents $\log_2 X,-d_i,1$. The maximum exponent magnitude is $O(n)$, the first two heights are fixed, and the last logarithmic height and absolute logarithm are $O_C(1+D-d_i)$. Thus the logarithm of the displayed absolute value is bounded below by $-O_C((1+D-d_i)\log n)$. Combining bounds gives

$$
1+D-d_{i+1}\ll_C(1+D-d_i)\log n.
$$

Starting at $d_1=D$, we reach $D-k\gg_\varepsilon n$ after $t$ steps. Consequently $R+1\gg t\gg \log n/\log\log n$. At least one of the four powers supplies a quarter of their total. Apply this to the four powers having the fewest twos to obtain the stated count of nineteen. The same proof, using the three powers directly, gives the triple assertion.

## Replay

Use Python 3.10 or later with assertions enabled. The included [graph.py](graph.py) has no external dependencies. In this directory run

    python -B graph.py

The graph check prints the table and checks the quadruples. The suffix check reports the width, prefix count, and a witness for optimality. Run `python -B graph.py graph` or `python -B graph.py suffix 50000` for the separate calculations. To reproduce the shorter span run `python -B graph.py suffix 20000`.

These are mathematical arguments with finite checks. They have not been formally verified. No claim about the priority of these results is intended.
