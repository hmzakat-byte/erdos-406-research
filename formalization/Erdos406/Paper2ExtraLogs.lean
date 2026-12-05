import Erdos406.Paper2Comparisons

/-! Separate enclosures for the two final numerical comparisons in 02-balance. -/

namespace Erdos406.Paper2

open Finset

private theorem log1m_upper (n : ℕ) (x hi : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hh :
      (∑ i ∈ range n, x ^ (i + 1) / ((i : ℝ) + 1)) + x ^ (n + 1) / (1 - x) < hi) :
    -Real.log (1 - x) < hi := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_of_nonneg hx0] at h
  obtain ⟨hl, _⟩ := abs_le.mp h
  linarith

theorem log_cost_small_upper : Real.log (1 + 1 / 135) < 0.00738010730 := by
  have h := log1m_upper 6 (1 / 136) 0.00738010730 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  rwa [show (1 : ℝ) - 1 / 136 = (1 + 1 / 135)⁻¹ by norm_num,
    Real.log_inv, neg_neg] at h

theorem log_135_upper : Real.log 135 < 4.905274778441 := by
  have h := log1m_upper 12 (7 / 135) 0.053244514519 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  rw [show (1 : ℝ) - 7 / 135 = (135 / 128)⁻¹ by norm_num, Real.log_inv, neg_neg] at h
  have hp : Real.log ((2 : ℝ) ^ (7 : ℕ)) = 7 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have eq : Real.log 135 = 7 * Real.log 2 + Real.log (135 / 128) := by
    rw [← hp, ← Real.log_mul
      (by norm_num : (2 : ℝ) ^ (7 : ℕ) ≠ 0) (by norm_num : (135 / 128 : ℝ) ≠ 0)]
    norm_num
  rw [eq]
  linarith [log_two_window.2]

theorem log_10_upper : Real.log 10 < 2.3025850930 := by
  have h := log1m_upper 21 (1 / 5) 0.2231435513143 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])
  rw [show (1 : ℝ) - 1 / 5 = (5 / 4)⁻¹ by norm_num, Real.log_inv, neg_neg] at h
  have hp : Real.log ((2 : ℝ) ^ (3 : ℕ)) = 3 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have eq : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [← hp, ← Real.log_mul
      (by norm_num : (2 : ℝ) ^ (3 : ℕ) ≠ 0) (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    norm_num
  rw [eq]
  linarith [log_two_window.2]

theorem alpha_lower_extra : 0.630929753570 < alpha := by
  obtain ⟨lo, hi⟩ := log_three_window
  have h3 : 0 < Real.log 3 := by linarith
  unfold alpha
  rw [lt_div_iff₀ h3]
  linarith [log_two_window.1]

theorem u_upper_extra : u < 0.025450 := by
  obtain ⟨h3l, h3h⟩ := log_three_window
  have h3 : 0 < Real.log 3 := by linarith
  have ha : alpha < 0.630929753573 := by
    unfold alpha
    rw [div_lt_iff₀ h3]
    linarith [log_two_window.2]
  have hf : 0.539694480896 < bigDenomExponent := by
    have eqf : bigDenomExponent = Real.log (U * T ^ 2) / (5 * Real.log 3) := by
      unfold bigDenomExponent U T
      ring
    rw [eqf, lt_div_iff₀ (by linarith : 0 < 5 * Real.log 3)]
    linarith [log_weight_window.1]
  have hd : 0 < 1 - alpha / 2 := by linarith
  unfold u c p
  rw [div_lt_iff₀ hd]
  linarith

#print axioms log_cost_small_upper
#print axioms log_135_upper
#print axioms log_10_upper
#print axioms alpha_lower_extra
#print axioms u_upper_extra

end Erdos406.Paper2
