# Lean checks for Erdős problem 406

This project formalizes selected argument steps at source commit
`1184ef6e6a5e5657f5884a5b31c4165d9909d4f5` of
[erdos-406-research](https://github.com/hmzakat-byte/erdos-406-research).
It uses Lean 4.19.0 and Mathlib v4.19.0. The project's Lean configuration
pins the toolchain and the Mathlib revision.

With Elan installed, run the following from this directory.

~~~sh
lake exe cache get
lake build
~~~

`AXIOMS.txt` records the successful build, including the axiom audit.
The main statements also print their dependencies at the end of their files.

## README mapping

| Paper | Lemma or step | Lean file and theorem |
|---|---|---|
| 1 | Cubing, endpoint, affine lookup, cubic remainder, buckets and rounding | `Erdos406/Paper1Lookup.lean`, `Band.lift`, `Band.endpoint`, `Band.last_digit`, `Band.cubic`, `Band.lookup`, `Band.middle`, `Band.bins`, `Band.guard`, `Band.precision` |
| 1 | Half-open band coordinates and inclusive coverage | `Erdos406/Paper1.lean`, `Erdos406.band_decompose`, `Erdos406.paper1_coverage` |
| 3 | Signed cube congruence, period and inheritance of low trits | `Erdos406/Paper3Periodicity.lean`, `Erdos406.signed_cube`, `Erdos406.signed_period`, `Erdos406.interval_inherit` |
| 3 | Scale split and propagation of the radius and bridge checks | `Erdos406/Paper3Intervals.lean`, `Erdos406.paper3_intervals` |
| 3 | Direct proof for the five exceptional offsets | `Erdos406/Paper3FiveOffsets.lean`, `Erdos406.five_offset_hits` |
| 3 | Scan-II endpoint inequality and concatenation of ranges | `Erdos406/Paper3Coverage.lean`, `Erdos406.scanII_cutoff`, `Erdos406.paper3_coverage` |
| 3 | Full coverage composition with the algebraic five-offset proof | `Erdos406/Paper3FromChecks.lean`, `Erdos406.paper3_coverage_from_checks` |
| 4 | Lemma 2, quadratic and quartic weighted cosine inequality and the smaller quartic parameter | `UniformBlocks/Bernstein.lean`, `UniformBlocks.weightedCosine_f2`, `UniformBlocks.weightedCosine_f4`, `UniformBlocks.weightedCosine_f4_star` |
| 4 | Quartic two-child iteration | `Erdos406/Paper4Tree.lean`, `Erdos406.quartic_weight_tree` |
| 4 | Clean lifts and their indicator identity | `Paper4Lifts.lean` and `Paper4LiftIndicators.lean`, `Erdos406.quartic_digit_lift`, `Erdos406.quartic_clean_lifts`, `Erdos406.quartic_clean_lift` |
| 4 | Unit residue bijection and half-split transport | `Paper4Order.lean`, `Paper4Units.lean`, `Paper4HalfSplit.lean`, `Paper4Transport.lean` with the `Erdos406.quartic_` theorems `order`, `unit_residue_bijection`, `half_split`, `exponent_transport` |
| 4 | Exact triangular Fourier mass | `Paper4Mass.lean` and `Paper4MassPrimitive.lean`, `Erdos406.tri_nonzero_mass` and `Erdos406.tri_primitive_mass` |
| 4 | Fourier inversion, triangle transform and \(0.794A^k\) bound | `Paper4Inversion.lean`, `Paper4TriangleTransform.lean`, `Paper4Geometric.lean`, `Paper4Triangle.lean` with `Erdos406.clean4_fourier`, `triangle_fourier`, `quartic_geometric`, `quartic_triangle_from_primitive` |
| 4 | Triangle estimate implies the explicit unresolved bound | `Erdos406/Paper4Count.lean`, `Erdos406.quartic_count_from_triangle` |
| 4 | Aligned block and strict length inequality | `Paper4Aligned.lean` and `Paper4Block.lean`, `Erdos406.aligned_block_from_loss` and `Erdos406.quartic_block_from_count` |
| 4 | Joint explicit conclusion from the primitive Fourier estimate | `Erdos406/Paper4FromPrimitive.lean`, `Erdos406.quartic_uniform_count_and_block_from_primitive` |
| 2 | Identity for the two branches of the moment cost | `Erdos406/Paper2Moment.lean`, `Erdos406.Paper2.moment_cost` |
| 2 | Exact exponent balance and rational logarithm comparisons | `Paper2Balance.lean` and `Paper2Comparisons.lean` with `Erdos406.Paper2.balance`, `final_comparisons`, `suffix_comparisons` |
| 2 | Count of exceptional-position sets | `Erdos406/Paper2Exceptional.lean`, `Erdos406.Paper2.exceptional_positions` |
| 2 | Substitution into the whole-power estimate (W) | `Erdos406/Paper2Count.lean`, `Erdos406.Paper2.conditional_count` |
| 2 | Sparse-digit and progression numerical margins | `Paper2Sparse.lean` and `Paper2Progression.lean`, `Erdos406.Paper2.sparse_exponent_comparison` and `Erdos406.Paper2.progression_spacing` |

## Proof boundaries

- The Paper 1 and Paper 3 coverage theorems each take the indicated scan
  results as explicit arguments. They use no compiled C/GMP search and do
  not trust an external program inside the Lean kernel.
- Lean proves Paper 4, Lemma 2, including both weights, the quartic
  margin at $\rho_*=0.79704$, and $\beta<0.746$. The proof checks the
  degree-10 and degree-16 Bernstein certificates over the rationals.
  The Paper 4 count theorem takes `triBound` from equation (triangle).
  The aligned-block theorem takes exactly the $2.60N^{1-\alpha}$
  count and proves the largest-power and strict $N^\alpha/9$ statements.
  The combined theorem takes the paper's primitive coefficient bound.
  The implication from the verified quartic weight inequality to that
  coefficient bound is still open in Lean. See [HANDOFF.md](HANDOFF.md).
- Paper 2's count theorem assumes the paper's uniform estimate (W) for the
  indicated count family and multiplier range. The constants for each fixed
  multiplier are allowed to depend on that multiplier. The theorem checks the
  optimization under this assumption. The analysis yielding (W), including
  the moment and leading-digit estimates, is not a Lean theorem in this project.
