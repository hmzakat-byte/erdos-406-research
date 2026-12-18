# Independent review

We welcome error reports as much as confirmations. Open an issue for each mathematical objection or reproducibility problem. Identify the commit you reviewed. Omit private details from logs.

## Repeated blocks and carries

1. Follow the [collision replay](updates/2026-12-18/collisions/README.md) with the optional Lean project set. Distinguish the modular pair count on an arbitrary integer from the ordinary collision count. They agree for a clean input.
2. Check the strict half-interval restriction on the carries. After discarding near-antipodal pairs, the failure fraction exceeds $1/16$. Verify the loss of six initial times in the quantitative conclusion.
3. Examine both directions of the centered-difference test in the [threshold search](updates/2026-12-18/collisions/shift/finite.md). For four proposed lower-half carries, distinguish abstract starting states from reachable ones.
4. For the [conditional law](updates/2026-12-18/collisions/point/law.md), check the moving endpoint in the cosine product, the role of the high residue for negative shifts and the nondegeneracy condition on the vanishing subsums. The collision bound is an assumption.

## Stopping and paired tests

1. Run the [stopping replay](updates/2026-12-17/stopping/) with `--full`. Compare the split of the signed interval at the sign change, the inverse lookup at a bin boundary, and the quadratic coefficient modulo the last block.
2. Check both phases for the negative reference with denominator eight. In the fractional table the additive distance uses the numerator length. The corresponding lifted integer can have many more digits.
3. For each eligible input test the exact power after ending the input, even when the branch can still continue. Compare digitwise recoding with balanced subtraction including the carry. The examples test attainment. The upper bounds require complete traversal.
4. Test the axiom audit and examine the three explicit hypotheses of `survivor_from_scans`. Reports using independent enumeration are particularly valuable.

## Leading digits and binary carries

1. Follow the [replay guide](updates/2026-12-12/leading/). Check the sign of the rotation error, the floor in the linear approximation and wraparound in the four modular visits.
2. Check both outward rounding bounds. Confirm that near a normalization boundary the filters retain the candidate. Compare the independently computed prefixes with the Lean witnesses.
3. Test the carry characterization at every bit, including above the power's leading binary bit. Distinguish the example at a fixed cut from the midpoint consequence.

## Uniform blocks and first occurrences

1. Run `python3 updates/2026-12-04/uniform-blocks/verify.py` and compare with the saved output. Check the folded cosine inequalities, including the strict margin used for the asymptotics.
2. Check the passage from primitive character sums to arbitrary intervals. In particular, track parity, the triangle centered at a half-integer, and the loss of partial blocks at both ends.
3. Distinguish the two questions of whether a power passes a finite digit test and whether its full expansion omits 2. Check the uniform error term with the integer floor retained in the main term.

## Counting argument

1. Specify the missing digit and the interval under consideration. Check how the proof treats short expansions, leading zeros, parity and arbitrary interval starts.
2. Check each transition from a digit sum to a character estimate. Pay particular attention to repeated slopes, conditioning on low digits and the uniformity of the estimates.
3. Reproduce the numerical inequalities. Check how finite calculations extend to arbitrary depth, how rounded constants enter the final balance and whether every loss fits the stated exponent.
4. Identify any imported lemma and state precisely where its hypotheses enter. A simpler proof of any step is welcome.

## Finite computation

1. Compare the coverage argument in the paper against the loops in the source. In particular check wraparound at the circular table boundary, unsigned arithmetic, and the outward rounding used in the three filters.
2. Record your operating system, compiler, library versions, thread count, commands, exit status and counts. Please distinguish a sample run, a rerun of the supplied program and an independent implementation.
3. For an independent check, use a different decomposition of the exponent or a separate implementation of the modular tests. A single missed survivor at any filtering stage matters, even if a later trit eliminates it.
4. If reporting a discrepancy, include the job interval and the first stage that disagrees. A residue without a 2 in a finite suffix is a candidate requiring more digits.

## Background

* [Erdős problem 406](https://www.erdosproblems.com/406) gives the finiteness question and references.
* [Saye, Journal of Integer Sequences 25 (2022), article 22.3.4](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.html) supplies the lower interval.
* [Lagarias, Ternary expansions of powers of 2](https://arxiv.org/abs/math/0512006) develops the counting and dynamical setting.
* [Thaler, A power saving in the count of exceptions to Erdős’s conjecture on ternary expansions of powers of 2](https://aixiv.online/abs/2611.01216) is related work on counting. Compare the hypotheses on multipliers and the explicit constants before comparing exponents.
