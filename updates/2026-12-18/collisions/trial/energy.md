# How many times must each digit occur?

Use the ordinary ternary expansion, with no leading zeros. There are $N=m-h+1$ starts and $c_w$ occurrences of each possible $h$-word $w$. Put
$$
 E=\sum_w c_w^2=N+2C,\qquad C=\sum_w \binom{c_w}{2}.
$$
A single count $C$ can give a simultaneous lower bound for each of the three digit frequencies, without knowing which words collided.

## The exact cutoff for a missing digit

If any one digit is missing, there are at most $K=2^h$ possible words. Write $N=qK+r$ with $0\le r<K$. Then
$$
 C\ \ge\ F(N,K)=K\binom q2+qr .
$$
Moving one occurrence from a larger cell to a smaller one decreases the pair count if their counts differ by at least two. This yields the minimum among arbitrary counts, which is enough here. The next chapter gives the formal calculation. If $t$ windows avoid a chosen digit, the weaker inequality $t(t-K)\le 2KC$ follows by Cauchy–Schwarz even if the remaining windows contain that digit. With $t_*$ the largest such integer up to $N$, at least $\lceil (N-t_*)/h\rceil$ occurrences are required, since each occurrence belongs to at most $h$ windows.

## A stronger finite certificate

Choose the digit of interest and let $T$ count its occurrences in the number. Write $j(w)$ for its multiplicity in a word $w$. There are $M_j=\binom hj2^{h-j}$ words with multiplicity $j$. For any integers $a\ge0$, $b>0$, we have
$$
 \boxed{T\ \ge\
 \left\lceil\frac{aN-E-\displaystyle\sum_{j=0}^h M_j
    \left\lfloor \max(0,a-bj)^2/4\right\rfloor}{bh}\right\rceil.}
$$
Indeed $(a-bj)c-c^2$ on nonnegative integers $c$ is maximized at an integer nearest to $\max(0,a-bj)/2$. Sum the maxima and use $\sum_w j(w)c_w\le hT$. The formula is independent of the chosen digit.

The calculator takes $1\le b\le64$ and maximizes over $a$. The numerator has forward difference
$$
 N-\sum_{j=0}^h M_j\left\lfloor\max(0,a-bj+1)/2\right\rfloor .
$$
It is nonincreasing and becomes nonpositive by $a=2N+bh$. This makes a binary search exact for each $b$. Each pair $(a,b)$ certifies its own bound. No claim of optimality over possible ternary expansions is needed. The calculator also uses the exact missing-digit cutoff above.

## Why the original target asks for so much

Now set $h=\lfloor\log_3 m\rfloor$ and let $m$ tend to infinity. Pick a start uniformly and let $W$ be its word. Let $p$ be the fraction of occurrences of one chosen digit in the $Nh$ positions counted with multiplicity. Using natural logarithms and entropy $H$, we have
$$
 2\log N-\log E\ \le\ H(W)\ \le\ h f(p),
 \qquad f(p)=-p\log p-(1-p)\log((1-p)/2).
$$
The left inequality is Jensen's inequality for the negative logarithm of the word probability. For the right inequality use subadditivity, maximize each coordinate entropy by splitting the other two frequencies equally, then use concavity of $f$. As $T\ge pN$, any lower limit for $p$ also holds for $T/m$.

**Consequence.** The proposed $C=O(m^{4/3})$ would imply that **each** of the three digits has lower limiting frequency at least $p_*$, the root in $(0,1/3)$ of
$$
 f(p_*)=\tfrac23\log 3,\qquad 0.0075<p_*<0.0076.
$$
Indeed $f$ is increasing up to $1/3$ and the entropy lower bound divided by $h$ tends to at least $(2/3)\log 3$. The interval for the root is checked by integer powers in the replay. If any digit occurs $o(m)$ times then $p\le T/N=o(1)$, so instead $C\ge m^{2-\log_3 2-o(1)}$. To prove finiteness of clean powers, even the strict inequality $C<F(N,2^h)$ for every sufficiently large exponent would suffice. That cutoff requires no fixed saving in the exponent.

## Measurements

The scan uses $h=\lfloor\log_3 m\rfloor$. The last column is the smallest of the three actual digit counts, obtained separately as a check. The preceding column uses only $N,h,C$.

| $n$ | $m$ | $h$ | Equal pairs $C$ | Missing-digit minimum | Certified per digit | Observed minimum |
|---:|---:|---:|---:|---:|---:|---:|
| 24 | 16 | 2 | 18 | 21 | 1 | 1 |
| 80 | 51 | 3 | 38 | 126 | 9 | 10 |
| 806 | 509 | 5 | 511 | 3,735 | 100 | 163 |
| 2,000 | 1,262 | 6 | 1,079 | 11,723 | 249 | 412 |
| 10,000 | 6,310 | 7 | 8,936 | 152,096 | 1,472 | 2,063 |
| 65,536 | 41,349 | 9 | 43,305 | 1,648,400 | 9,431 | 13,751 |
| 93,590 | 59,049 | 10 | 29,778 | 1,672,608 | 11,551 | 19,629 |
| 842,314 | 531,441 | 12 | 265,641 | 34,209,510 | 113,023 | 176,851 |
| 7,580,826 | 4,782,969 | 14 | 2,390,049 | 695,749,572 | 1,045,303 | 1,593,256 |

For the final row a single certificate is $a=11,b=2$. This gives at least 1,045,303 twos from $C$ alone, compared with 321,057 by the first Cauchy bound. The number of trits is exactly $3^{14}$.

The complete scan $9\le n\le65{,}536$ had just five failures of the strict cutoff, at $9,13,14,15,26$. Direct expansion shows a 2 in each. The last case has $C=F=24$ but eight distinct two-trit words, already more than the four available to a clean input. Across this scan the exact integer check $C^3\le m^4$ always passed. The final three rows above are individual tests beyond this range. These measurements assess the proposed criterion and do not extend the project's verified range.

**Open step.** A way to attack only the missing-digit problem would be to bound the number of constant windows in the multiples in [the run comparison](../nyx/runs.md) by less than $F(N,2^h)$ for each sufficiently large exponent. The comparison is one-sided at this precise threshold, so this is a sufficient condition. Even one suitable width or one suitable interval of starts would do. The arithmetic estimate for that particular exponent remains missing.
