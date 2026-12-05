import Erdos406.Paper2Comparisons
import Mathlib.Tactic.Positivity

namespace Erdos406.Paper2

/-- Substitution in the uniform whole-power estimate (W) in 05-leadnew.md.
The constant in (W) may depend on the fixed leading-depth multiplier. -/
theorem conditional_count (survivors : ℕ → ℕ → ℕ)
    (hW : ∀ v : ℝ, 0 ≤ v → v ≤ 0.028 →
      ∃ K : ℝ, ∀ start N : ℕ, 0 < N →
        (survivors start N : ℝ) ≤ K * ((N : ℝ) ^ (1 - c * (p + v)) +
          (N : ℝ) ^ (bigDenomExponent + alpha * v / 2))) :
    ∃ C : ℝ, ∀ start N : ℕ, 0 < N →
      (survivors start N : ℝ) ≤ C * (N : ℝ) ^ (0.547722972 : ℝ) := by
  obtain ⟨hu0, hu1, hg⟩ := final_comparisons
  obtain ⟨K, hK⟩ := hW u hu0.le hu1.le
  refine ⟨2 * max 0 K, ?_⟩
  intro start N hN
  have hbase : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp := Real.rpow_le_rpow_of_exponent_le hbase hg.le
  have h := hK start N hN
  change (survivors start N : ℝ) ≤
    K * ((N : ℝ) ^ gamma + (N : ℝ) ^ (bigDenomExponent + alpha * u / 2)) at h
  rw [← balance] at h
  calc
    (survivors start N : ℝ) ≤ K * ((N : ℝ) ^ gamma + (N : ℝ) ^ gamma) := h
    _ ≤ max 0 K * ((N : ℝ) ^ gamma + (N : ℝ) ^ gamma) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ max 0 K * ((N : ℝ) ^ (0.547722972 : ℝ) + (N : ℝ) ^ (0.547722972 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hp) (le_max_left _ _)
    _ = _ := by ring

#print axioms conditional_count

end Erdos406.Paper2
