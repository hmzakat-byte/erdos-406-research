import Erdos406.Paper2Balance
import Erdos406.Paper2Logs

namespace Erdos406.Paper2

private theorem alpha_window : 0.630929753570 < alpha ∧ alpha < 0.630929753573 := by
  obtain ⟨h2l, h2u⟩ := log_two_window
  obtain ⟨h3l, h3u⟩ := log_three_window
  have h3 : 0 < Real.log 3 := by linarith
  unfold alpha
  constructor
  · rw [lt_div_iff₀ h3]
    linarith
  · rw [div_lt_iff₀ h3]
    linarith

theorem final_comparisons : 0 < u ∧ u < 0.028 ∧ gamma < 0.547722972 := by
  obtain ⟨hal, hau⟩ := alpha_window
  obtain ⟨h3l, h3u⟩ := log_three_window
  obtain ⟨hwl, hwu⟩ := log_weight_window
  have h3 : 0 < Real.log 3 := by linarith
  have hf : 0.539694480896 < bigDenomExponent ∧ bigDenomExponent < 0.539694480900 := by
    have eqf : bigDenomExponent = Real.log (U * T ^ 2) / (5 * Real.log 3) := by
      unfold bigDenomExponent U T
      ring
    rw [eqf]
    have hp : 0 < 5 * Real.log 3 := by linarith
    constructor
    · rw [lt_div_iff₀ hp]
      linarith
    · rw [div_lt_iff₀ hp]
      linarith
  obtain ⟨hfl, hfu⟩ := hf
  have hd : 0 < 1 - alpha / 2 := by linarith
  have hu0 : 0 < u := by
    unfold u c p
    rw [lt_div_iff₀ hd]
    linarith
  have hu1 : u < 0.02544971442 := by
    unfold u c p
    rw [div_lt_iff₀ hd]
    linarith
  refine ⟨hu0, by linarith, ?_⟩
  rw [balance]
  have hprod : alpha * u ≤ (0.630929753573 : ℝ) * 0.02544971442 :=
    mul_le_mul hau.le hu1.le hu0.le (by norm_num)
  linarith

theorem suffix_comparisons : 6 / 5 < b ∧ b < 5 / 4 ∧ 1 - c * b < 0.548731256 := by
  obtain ⟨hnl, hnu⟩ := log_crossing_num_window
  obtain ⟨hdl, hdu⟩ := log_crossing_den_window
  have hd : 0 < Real.log ((9 / 4 : ℝ) * J * rho ^ 2) := by linarith
  have hbl : 1.222717759454 < b := by
    unfold b
    rw [lt_div_iff₀ hd]
    linarith
  have hbu : b < 1.222717759468 := by
    unfold b
    rw [div_lt_iff₀ hd]
    linarith
  have hc : 0.369070246427 ≤ c := by
    unfold c
    linarith [alpha_window.2]
  have hp : (0.369070246427 : ℝ) * 1.222717759454 ≤ c * b :=
    mul_le_mul hc hbl.le (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms final_comparisons
#print axioms suffix_comparisons

end Erdos406.Paper2
