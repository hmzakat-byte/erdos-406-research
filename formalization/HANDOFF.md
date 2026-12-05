# Remaining proof obligations

## Paper 4. Primitive Fourier estimate and explicit intervals

Lemma 3 is proved in `Erdos406/Paper4Primitive.lean`. The theorem
`primitive_weighted` works with the weights certified by Lemma 2.
The specializations `quadratic_primitive`, `quartic_primitive`, and
`quartic_primitive_star` instantiate the paper's three parameters.

The proof works in exponent coordinates of the cyclic group generated
by 4. `Paper4PrimitiveSplit.lean` checks the additive upper subgroup,
its primitive phase, and the common cubing unit used in inverse
slopes. `Paper4PrimitiveProduct.lean` and
`Paper4PrimitiveReindex.lean` reindex the sum by clean ternary words
and factor its high word into cosines. `Paper4PrimitiveChildren.lean`
checks prefix congruence, distinct children, and the initial cosine
factor of one half. `Paper4PrimitiveTree.lean` uses Lemma 2 to
bound each pair and counts the equally weighted completions.

Applying `quartic_primitive` discharges the primitive estimate in
`quartic_triangle` and `quartic_uniform_count_and_block`, which
proves parts 1 and 2 of Theorem 1. See `AXIOMS.txt` for the
fresh default-build audit. The finite converse and uniform
asymptotics in parts 3 and 4 remain formalization targets.

## Paper 2. Scope of the conditional statement

`conditional_count` assumes Eq. (W), uniformly in interval start and
length for each fixed admissible leading multiplier. The substitutions,
branch-cost formula, rational log bounds, and sparse-digit and
progression comparisons are compiled. Derivations of the moment
estimates, (L), and (W) for the actual digit tests are outside the
formalization. No missing hypothesis or off-by-one error was identified
in the checked reductions.

## Papers 1 and 3. Certificate interfaces

The original band lookup proofs are included with a Lean 4.19 API
compatibility edit to integer cancellation. The new coverage theorems
consume exactly the stated verification ranges as inputs, and
`paper3_coverage_from_checks` supplies the five-exception premise
through the symbolic proof in `Paper3FiveOffsets.lean`. The C/GMP
scans and the finite signed-offset sweeps remain external.
