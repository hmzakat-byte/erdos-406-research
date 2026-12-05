# Remaining proof obligations

No theorem reached three failed targeted builds. The unresolved Paper 4
theorems below are open work, with no compiler failure to report for
their signatures. Their declarations are absent from the source build.

## Paper 4. Primitive Fourier estimate from the quartic weight

```lean
theorem quartic_primitive (hWeight : weightBound) (r : ℕ) (t : ℤ)
    (hr : 1 ≤ r) (ht : ¬ (3 : ℤ) ∣ t) :
    ‖primitive r t‖ ≤ p4Beta*p4A^r
```

The planned main goal in the context of these parameters is
`⊢ ‖primitive r t‖ ≤ p4Beta*p4A^r`. No failing compiler diagnostic
exists for this theorem because the full proof was not taken to a build.

The unit order, unit residue bijection and affine exponent transport
are checked in `Paper4Order.lean`, `Paper4Units.lean` and
`Paper4Transport.lean`. The latter supplies the exact exponent slope
for a fixed low word. Use that result to reindex the primitive sum by
clean low and high words, factor the independent high digits, and apply
`quartic_weight_tree` to the inverse images of the successive low
prefixes. The remaining Lean work is the finite-sum reindexing, the
cosine product identity with the initial $1/2$, and the proof that the
inverse-prefix children are the two distinct labels required by the
weighted tree. The algebraic transport alone does not establish that
estimate.

The checked `quartic_triangle_from_primitive` takes precisely the
primitive bound as its premise. Applying it to the missing theorem
would prove the locked `quartic_triangle`. Applying
`quartic_uniform_count_and_block_from_primitive` would prove
`quartic_uniform_count_and_block` with exactly the original constants
and threshold. Neither dependent `hWeight` theorem was built with an
extra premise under its original name.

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
