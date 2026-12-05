import Erdos406.Paper2ExtraLogs

namespace Erdos406.Paper2

noncomputable def delta : ℝ := alpha - (1 / 4 : ℝ) * Real.log 10 / Real.log 3

theorem progression_spacing :
    (1 - alpha / 2) * u < delta * (1 - 0.009 - 0.035 * 4.12) / (1 + 4.12) := by
  obtain ⟨h3l, _⟩ := log_three_window
  have h3 : 0 < Real.log 3 := by linarith
  have hlog : Real.log 10 / Real.log 3 < 2.095904 := by
    rw [div_lt_iff₀ h3]
    linarith [log_10_upper]
  have hdelta : 0.1069 ≤ delta := by
    unfold delta
    rw [mul_div_assoc]
    linarith [alpha_lower_extra]
  have hcoef : 1 - alpha / 2 ≤ 0.684535123215 := by linarith [alpha_lower_extra]
  have hl := mul_le_mul hcoef u_upper_extra.le final_comparisons.1.le
    (by norm_num : (0 : ℝ) ≤ 0.684535123215)
  have hr := mul_le_mul_of_nonneg_right hdelta
    (by norm_num : (0 : ℝ) ≤ (1 - 0.009 - 0.035 * 4.12) / (1 + 4.12))
  rw [mul_div_assoc]
  linarith only [hl, hr]

#print axioms progression_spacing

end Erdos406.Paper2
