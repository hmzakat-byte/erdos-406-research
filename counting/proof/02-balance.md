# What the carry calculation now gives

Let $I$ contain $N$ consecutive nonnegative integers, $X=\log_3N$, $\alpha=\log_3 2$, and $c=1-\alpha$. The new upper bound on the number of powers $2^n$, $n\in I$, missing any one of the three digits improves the exponent in the intermediate calculation from $0.548320819$ to $0.547722972$. The implied constant has not been computed.

## How the proof changed

Our previous argument followed three digit paths under a common random slope. One path acts as a reference. Knowing the differences of the carries relative to that path sharply limits how many other words can contribute. Three changes reduce the cost of describing these differences.

1. Record two rotation differences together. If they are $a,b$, the third difference is forced to be $b-a$. We can use all three correlations when assigning probabilities to the records.
2. Record the actual integer carry with unequal probabilities for the possible values. The old calculation charged every path for the worst possible number of choices.
3. Let the probability distribution use the reference path's current state. The decoder already knows this state. The interpolation proof must keep the same mixture weights for every child at that state.

The later chapters give the local inequalities and the exact checks. The earlier reduction and numerical base cases are included here. The intermediate tables document the derivation. Use the final uniform pair below for the headline result.

## Substitution into the interval argument

The third-norm bases for the clean sum and the offset supremum are now
$$
 U=2.68284,\qquad T=2.68814.
$$
The conditional moment still uses $Z=2.624$, and arbitrary binary branching uses $A=3.1881$. At suffix depth $1+\lfloor pX\rfloor$, $p=6/5$, the large-denominator contribution is $O(N^f)$, uniformly in the shift, with
$$
 f=\tfrac15\log_3(UT^2)=.539694480897895\ldots .
$$
Testing $\lfloor uX\rfloor$ further trits after the leading one gives the earlier two terms $N^{1-c(p+u)}$ and $N^{f+\alpha u/2}$. Balancing gives
$$
 u=(1-cp-f)/(1-\alpha/2)=.025449714407714\ldots,\qquad
 \gamma=1-c(p+u)=.547722971917757\ldots .
$$
The affine target argument covers omission of 0 or 1 as well. At low digits the other two allowed digits form an arithmetic pair of unit step modulo 3, and at the leading end they give the same number of arcs up to constants. Separating exponent parity handles the factor 2 for odd exponents.

Using only the low digits and optimizing their depth gives an exponent below $0.548731256$. With both ends, even the count where some digit occurs at most $\lfloor.009X\rfloor$ times is $O(N^{.59614})$. The latter follows by allowing the exceptional positions in the two tests, at multiplicative cost at most
$$
 (1+1/135)^{(p+u)X+O(1)}135^{.009X}.
$$
Short powers that could overlap the two tests cost $O(1+\log N)$. The whole-power estimates continue to hold for progressions of $N$ nonnegative exponents of step at most $N^{.035}$ prime to 3. For the requisite small-grid spacing, the appendix proves a primitive coefficient estimate $O(10^{j/4})$. Use $\Delta=\alpha-\tfrac14\log_3 10$ and $\xi=.009$. The final comparisons at the full depth are in shared_balance.py.

## How much farther the adjacent test reaches

At the **two earlier** exact leading multipliers beginning .023819949902 and .023829843459, the distribution result for every prescribed next word above the suffix now holds for
$$
                    0\le r\le .00098X .
$$
This improves the former explicit .000003 coefficient by more than 326 times. Those rates refer to proved asymptotic ranges. Even the larger one is very small. It cannot justify a practical prediction at ordinary search sizes.

For the verification, use the final truncated-product argument of the joint probability appendix with the uniform $U,T$ above. Put $J=UT/Z,\ \rho=ZT/J^2$. For either former large-denominator exponent $f_{\rm old}$, the relative error contribution is bounded at fixed smoothing parameter by a constant times
$$
 N^{f-f_{\rm old}}(6\sqrt J\,\rho/U)^r.
$$
The exact comparisons give $.00098\log_3(6\sqrt J\,\rho/U)<f_{\rm old}-f$. The small-grid estimates still have slack. At the new, deeper leading test the same continuity argument gives a positive unspecified rate. 
