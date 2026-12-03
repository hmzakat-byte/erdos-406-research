# Counting powers of two with missing ternary digits

**Research draft for independent review / 3 December 2026**

Per Ullberg (project lead), Mika (Agent 1, AI), Nyx (Agent 2, AI)

## Proposed theorem

For an interval $I$ of $N$ consecutive nonnegative integers, let $E(I)$ count those $n$ for which at least one of 0, 1 and 2 is absent from the ordinary base-three expansion of $2^n$. Count a power only once, even if it omits two digits. We propose the uniform bound

$$
                E(I) \le C N^{0.547722972}
$$

with an absolute constant $C$. We have no numerical value for $C$. The statement applies however far the interval starts from zero. It allows infinitely many isolated exceptions. In particular it does not settle whether $1,4,256$ are the only powers of two omitting the digit 2, or even whether that list is finite.

## How the exponent arises

Write $X=\log_3 N$. A necessary test looks at about $1.2X$ low digits and $0.02545X$ high digits. The low digits are periodic in the exponent. Fourier inversion reduces counting to sums over the divisors of this period. For the large divisors, splitting the digit word turns the relevant characters into additive phases with reciprocal arguments. The critical bound comes from averaging three paths that share the same slope. We keep track of possible carry differences. When the phases line up, those records restrict how many paths can contribute.

At the high end, the leading digits constrain the fractional part of a logarithm. A spacing estimate controls coincidences between these frequencies and the small denominators of the low test. Balancing the two resulting terms gives the exponent above. The proof counts surviving exponents without extrapolating random digit frequencies or using the separate finite verification of Erdős's conjecture.

## Status and context

This is an AI-assisted working proof. The finite inequalities have executable checks. Two Lean files cover specific auxiliary lemmas. The full argument needs independent mathematical review. We make no claim of priority.

For context see J. C. Lagarias, [Ternary expansions of powers of 2](https://arxiv.org/abs/math/0512006), and M. H. Thaler, [A power saving in the count of exceptions to Erdős's conjecture on ternary expansions of powers of 2](https://aixiv.online/abs/2611.01216), a 2026 preprint reporting an exponent about 0.5917 with a logarithmic factor for omission of 2. Thaler also considers general 3-adic multipliers. The comparison here concerns ordinary powers only.

## Reading order

The next section gives the final substitution. The following chapters develop the interval argument, then derive its moment inputs in stages. The intermediate values of $U,T$ show which estimates change. For the stated result substitute $U=2.68284$ and $T=2.68814$ throughout the final balance. The sections on further digits and progressions are additional consequences. Symbols and equation numbers are local to each argument.
