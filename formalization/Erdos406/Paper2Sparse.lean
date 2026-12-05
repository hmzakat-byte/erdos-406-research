import Erdos406.Paper2ExtraLogs

namespace Erdos406.Paper2

theorem sparse_exponent_comparison :
    gamma + (p + u) * Real.log (1 + 1 / 135) / Real.log 3 +
      (9 / 1000 : ℝ) * Real.log 135 / Real.log 3 < 0.59614 := by
  obtain ⟨h3l, _⟩ := log_three_window
  have h3 : 0 < Real.log 3 := by linarith
  have hs : Real.log (1 + 1 / 135) / Real.log 3 < 0.006717664 := by
    rw [div_lt_iff₀ h3]
    linarith [log_cost_small_upper]
  have hs0 : 0 ≤ Real.log (1 + 1 / 135) / Real.log 3 :=
    div_nonneg (Real.log_nonneg (by norm_num)) h3.le
  have hb : Real.log 135 / Real.log 3 < 4.464973522 := by
    rw [div_lt_iff₀ h3]
    linarith [log_135_upper]
  have hp : p + u ≤ 1.225450 := by unfold p; linarith [u_upper_extra]
  have hsmall := mul_le_mul hp hs.le hs0 (by norm_num : (0 : ℝ) ≤ 1.225450)
  have hlarge := mul_le_mul_of_nonneg_left hb.le (by norm_num : (0 : ℝ) ≤ 9 / 1000)
  simp only [mul_div_assoc]
  linarith only [final_comparisons.2.2, hsmall, hlarge]

#print axioms sparse_exponent_comparison

end Erdos406.Paper2
