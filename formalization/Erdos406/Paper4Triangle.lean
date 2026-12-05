import Erdos406.Paper4TriangleTransform
import Erdos406.Paper4TriangleError

/-! The Fourier bridge from the primitive coefficient estimate to the exact triangle bound. -/

open Finset
open scoped BigOperators

namespace Erdos406

open Paper4MassAux Paper4TriangleAux

theorem quartic_triangle_from_primitive
    (hPrimitive : ∀ (r : ℕ) (t : ℤ), 1 ≤ r → ¬ (3 : ℤ) ∣ t →
      ‖primitive r t‖ ≤ p4Beta*p4A^r) :
    triBound := by
  intro k m c hm
  let q := (3 : ℕ)^k
  have hq : 0 < q := by dsimp [q]; positivity
  let F (t : ℕ) : ℂ := primitive k (t : ℤ) * cExp q (-(t : ℤ)*c) *
    (triFourierNorm m q t : ℂ)
  let mainTerm := (m : ℝ)*(2/3 : ℝ)^k
  have ht0 : F 0/(q : ℂ) = (mainTerm : ℂ) := by
    dsimp [F, mainTerm]
    simp only [Nat.cast_zero, neg_zero, zero_mul, cExp_zero, mul_one, primitive_zero,
      tri_norm_at_zero m q hm]
    push_cast [q]
    rw [div_pow]
    ring
  have hx :
      (triangleCleanTotal k m c : ℂ) - (mainTerm : ℂ) =
        (∑ t ∈ (range q).erase 0, F t) / (q : ℂ) := by
    have h := triangle_fourier k m c
    change (triangleCleanTotal k m c : ℂ) = (∑ t ∈ range q, F t) / (q : ℂ) at h
    have hs := sum_erase_add (range q) F (mem_range.mpr hq : (0 : ℕ) ∈ range q)
    rw [h, ← hs, add_div, ht0, add_sub_cancel_right]
  have hsum : |triangleCleanTotal k m c - mainTerm| ≤ errSum k m := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hx,
      norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (norm_sum_le _ _).trans_eq ?_
    refine sum_congr rfl fun t _ => ?_
    simp only [F, norm_mul, exp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tri_nonneg m q t), errCoeff]
    rfl
  exact hsum.trans_lt (err_lt hPrimitive k m hm)

#print axioms quartic_triangle_from_primitive

end Erdos406
