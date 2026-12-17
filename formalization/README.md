# Lean checks for Erdős problem 406

This project checks selected arguments in the accompanying papers.
It uses Lean 4.19.0 and Mathlib v4.19.0. The project's Lean configuration
pins the toolchain and the Mathlib revision.

## Reproduce the Lean build

From a clean checkout, install Git, Elan, and Python 3.12. Run the
following from the repository root in Bash. The version files pin
Lean 4.19.0 and every Mathlib dependency.

~~~bash
(
  set -euo pipefail
  sha256sum -c SHA256SUMS
  cd formalization
  sha256sum -c SHA256SUMS
  lean --version
  MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache" lake exe cache get
  lake build 2>&1 | tee /tmp/erdos406-lean-build.log
  python3 check_audit.py /tmp/erdos406-lean-build.log
  lake env lean AllLocalAxioms.lean
)
~~~

`lake exe cache get` fetches the compiled dependency cache for the
committed revisions into the checkout's ignored cache directory. The build compiles the project's proof modules.
The audit checker compares theorem names and axiom dependencies with
[AXIOMS.txt](AXIOMS.txt), independent of build order and log paths.
The expected result is 208 named declarations. A second check,
[AllLocalAxioms.lean](AllLocalAxioms.lean), collects the dependencies
of every theorem declaration in the imported project modules. It fails
on any axiom outside `propext`, `Quot.sound` and `Classical.choice`.
The [recorded run](THEOREMS.txt) covered 939 theorem declarations
(including generated ones) across 76 project modules. This is a separate
count from the 208 explicitly selected for the per-declaration audit.
Both checks allow explicit theorem hypotheses, including scan bounds.

## README mapping

| Paper | Lemma or step | Lean file and theorem |
|---|---|---|
| 17 December | Exact characterization of a clean four-trit suffix for every exponent | [ZeroCenters.lean](Erdos406/ZeroCenters.lean), `Erdos406.ZeroTail.four_clean_iff` |
| 17 December | Exponent lengths and first occurrences at positions 189, 104 and 98, plus conditional restrictions on survivors | [ZeroTail.lean](Erdos406/ZeroTail.lean), `witness_parameters`, `witness_first_two`, `paired_first_two`, `three_lengths_fail`, `survivor_from_scans` |
| 17 December | Lengths, clean quotient block, both balanced weights and minimum over all nine recodings for the 104 example | [ZeroCosts.lean](Erdos406/ZeroCosts.lean), `paired_parameters`, `paired_block`, `paired_costs` |
| 12 December | Exact carries, equality of paths and an example of different outputs | [ExactCarries.lean](Erdos406/ExactCarries.lean), `Carry.transition`, `Carry.same_path_iff`, `Carry.collision`, `Carry.collision_digits` |
| 12 December | Preservation of digits above the ternary cut | [CarryHead.lean](Erdos406/CarryHead.lean), `Carry.digit_above_cut`, `Carry.midpoint_hit_preserved` |
| 12 December | Four modular candidates and conditional coverage for exponents from 400 | [LeadingRotation.lean](Erdos406/LeadingRotation.lean), `Leading.four_coverage` and [LeadingScan.lean](Erdos406/LeadingScan.lean), `Leading.leading_from_scan` |
| 12 December | Interval certificates and first leading hits at positions 79, 76 and 56 | [LeadingBounds.lean](Erdos406/LeadingBounds.lean), [LeadingPrefix.lean](Erdos406/LeadingPrefix.lean) and [LeadingWitnesses.lean](Erdos406/LeadingWitnesses.lean), `Leading.first_79`, `Leading.first_76`, `Leading.first_56` |
| 3, 12 December | First trailing hit at position 57 and exact two-ended width of the witness | [SharpTail.lean](Erdos406/SharpTail.lean), `sharp_tail`, `sharp_tail_hit` and [SharpVerified.lean](Erdos406/SharpVerified.lean), `sharp_witness_exact`, `sharp_from_other_survivors` |
| 1 | Cubing, endpoint, affine lookup, cubic remainder, buckets and rounding | `Erdos406/Paper1Lookup.lean`, `Band.lift`, `Band.endpoint`, `Band.last_digit`, `Band.cubic`, `Band.lookup`, `Band.middle`, `Band.bins`, `Band.guard`, `Band.precision` |
| 1 | Half-open band coordinates and inclusive coverage | `Erdos406/Paper1.lean`, `Erdos406.band_decompose`, `Erdos406.paper1_coverage` |
| 3, revision | Simultaneous prescription, upper bound with no scan premise | [TwoEnds.lean](Erdos406/TwoEnds.lean), `Erdos406.prescribe_ends`. Supporting files are `JointScales`, `TwoEndsGrid`, `TwoEndsHead` and `TwoEndsTail`. |
| 3, revision | Extended coverage, translates, full middle precision, quadratic congruence | [TwoEndsCoverage.lean](Erdos406/TwoEndsCoverage.lean), `twoEnds_coverage`, `twoEnds_translate`, `twoEnds_middle_unique`, `twoEnds_quadratic` |
| 3, revision | Sharp width 56 and unique extremal exponent from finite inputs | [TwoEndsSharp.lean](Erdos406/TwoEndsSharp.lean), `sharp_from_scan` |
| 3, revision | Reconstruction from both folded residues and the units trit | [TwoEndsFold.lean](Erdos406/TwoEndsFold.lean), `folded_unique`, `paired_digits_iff`, `folded_reconstruct` |
| 3 | Signed cube congruence, period and inheritance of low trits | `Erdos406/Paper3Periodicity.lean`, `Erdos406.signed_cube`, `Erdos406.signed_period`, `Erdos406.interval_inherit` |
| 3 | Scale split and propagation of the radius and bridge checks | `Erdos406/Paper3Intervals.lean`, `Erdos406.paper3_intervals` |
| 3 | Direct proof for the five exceptional offsets | `Erdos406/Paper3FiveOffsets.lean`, `Erdos406.five_offset_hits` |
| 3 | Scan-II endpoint inequality and concatenation of ranges | `Erdos406/Paper3Coverage.lean`, `Erdos406.scanII_cutoff`, `Erdos406.paper3_coverage` |
| 3 | Full coverage composition with the algebraic five-offset proof | `Erdos406/Paper3FromChecks.lean`, `Erdos406.paper3_coverage_from_checks` |
| 4 | Lemma 2, both weights and the smaller quartic parameter | `UniformBlocks/Bernstein.lean`, `weightedCosine_f2`, `weightedCosine_f4`, `weightedCosine_f4_star` |
| 4 | Quartic two-child iteration | `Erdos406/Paper4Tree.lean`, `Erdos406.quartic_weight_tree` |
| 4 | Clean lifts and their indicator identity | `Paper4Lifts.lean` and `Paper4LiftIndicators.lean`, `Erdos406.quartic_digit_lift`, `Erdos406.quartic_clean_lifts`, `Erdos406.quartic_clean_lift` |
| 4 | Unit residue bijection and half-split transport | `Paper4Order.lean`, `Paper4Units.lean`, `Paper4HalfSplit.lean`, `Paper4Transport.lean` with the `Erdos406.quartic_` theorems `order`, `unit_residue_bijection`, `half_split`, `exponent_transport` |
| 4 | Exact triangular Fourier mass | `Paper4Mass.lean` and `Paper4MassPrimitive.lean`, `Erdos406.tri_nonzero_mass` and `Erdos406.tri_primitive_mass` |
| 4 | Fourier inversion, triangle transform and \(0.794A^k\) bound | `Paper4Inversion.lean`, `Paper4TriangleTransform.lean`, `Paper4Geometric.lean`, `Paper4Triangle.lean` with `Erdos406.clean4_fourier`, `triangle_fourier`, `quartic_geometric`, `quartic_triangle_from_primitive` |
| 4 | Triangle estimate implies the explicit unresolved bound | `Erdos406/Paper4Count.lean`, `Erdos406.quartic_count_from_triangle` |
| 4 | Aligned block and strict length inequality | `Paper4Aligned.lean` and `Paper4Block.lean`, `Erdos406.aligned_block_from_loss` and `Erdos406.quartic_block_from_count` |
| 4 | Lemma 3, primitive Fourier estimate for all three parameter choices | `Erdos406/Paper4Primitive.lean`, `quadratic_primitive`, `quartic_primitive`, `quartic_primitive_star` |
| 4 | Theorem 1, parts 1 and 2, explicit count and aligned block in both rows | `Erdos406/Paper4FromPrimitive.lean` and `Erdos406/Paper4Quadratic.lean`, `quartic_uniform_count_and_block`, `quadratic_uniform_count_and_block` |
| 4 | First-hit Fourier coefficients and Equation (6) | `Erdos406/Paper4HitFourier.lean`, `firstHit_fourier`, `quartic_triangle_hit` |
| 4 | Theorem 1, part 3, finite converse in both rows | `Erdos406/Paper4Converse.lean`, `quartic_finite_converse`, `quadratic_finite_converse` |
| 4 | Unsmoothed geometric sum, mass bound, and Equations (8) and (9) | `Erdos406/Paper4RawMass.lean` and `Erdos406/Paper4RawFourier.lean`, `raw_fourier_norm_le`, `raw_nonzero_mass`, `quartic_raw_count`, `quartic_raw_hit` |
| 4 | Theorem 1, part 4, explicit depth error and uniform asymptotics | `Erdos406/Paper4DepthLimit.lean` and `Erdos406/Paper4Asymptotics.lean`, `p4_depth_error_bound`, `p4_depth_limit`, `quartic_uniform_asymptotics`, `quadratic_uniform_asymptotics` |
| 2 | Identity for the two branches of the moment cost | `Erdos406/Paper2Moment.lean`, `Erdos406.Paper2.moment_cost` |
| 2 | Exact exponent balance and rational logarithm comparisons | `Paper2Balance.lean` and `Paper2Comparisons.lean` with `Erdos406.Paper2.balance`, `final_comparisons`, `suffix_comparisons` |
| 2 | Count of exceptional-position sets | `Erdos406/Paper2Exceptional.lean`, `Erdos406.Paper2.exceptional_positions` |
| 2 | Substitution into the whole-power estimate (W) | `Erdos406/Paper2Count.lean`, `Erdos406.Paper2.conditional_count` |
| 2 | Sparse-digit and progression numerical margins | `Paper2Sparse.lean` and `Paper2Progression.lean`, `Erdos406.Paper2.sparse_exponent_comparison` and `Erdos406.Paper2.progression_spacing` |

## Proof boundaries

- The [stopping searches](../updates/2026-12-17/stopping/) establish upper bounds by external computation. The first-hit and cost witnesses use kernel computation. In `survivor_from_scans`, the length, two weights and recoding cost are parameters. Applications must supply their intended values and the three bounds for those values. Lean does not prove that the enumerators cover all inputs.

- The [leading-digit replay](../updates/2026-12-12/leading/) supplies the logarithm bounds, the exhaustive candidate tests and the small cases. `leading_from_scan` takes the window and scan premises explicitly. The exact witnesses, the carry characterization and its collision are unconditional. `midpoint_hit_preserved` assumes a leading 2 within 79 digits for the given exponent.
- In `prescribe_ends`, the paper's width is the Lean index plus one. The upper bound is unconditional. The matching order lower bound, the Subspace Theorem argument and the Fourier completion estimate are paper proofs.
- [Scans III and IV](../updates/2026-12-05/two-ends/) supply the low-102 test and the filtered two-end test. The new `sharp_from_other_survivors` discharges the witness check in Lean. The original `witness.py` remains an independent calculation. The uniqueness of the latest trailing hit is recorded computationally.

- The Paper 1 and Paper 3 coverage theorems each take the indicated scan
  results as explicit arguments. They use no compiled C/GMP search and do
  not trust an external program inside the Lean kernel.
- Paper 4's Lemmas 2 and 3 are compiled for the three stated weight
  parameters. Theorem 1 is compiled for both parameter rows, with
  the original constants, thresholds, and uniformity in interval start.
- Paper 2's count theorem assumes the paper's uniform estimate (W) for the
  indicated count family and multiplier range. The constants for each fixed
  multiplier are allowed to depend on that multiplier. The theorem checks the
  optimization under this assumption. The analysis yielding (W), including
  the moment and leading-digit estimates, is not a Lean theorem in this project.
