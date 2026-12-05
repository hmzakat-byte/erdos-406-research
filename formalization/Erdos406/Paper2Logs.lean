import Erdos406.Paper2Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Rational Taylor enclosures for the finite logarithmic comparisons. -/

namespace Erdos406.Paper2

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem log_window (n : ℕ) (x lo hi : ℝ) (hx0 : 0 ≤ x) (hx : x < 1)
    (hl : lo <
      (∑ i ∈ range n, x ^ (i + 1) / ((i : ℝ) + 1)) - x ^ (n + 1) / (1 - x))
    (hh :
      (∑ i ∈ range n, x ^ (i + 1) / ((i : ℝ) + 1)) + x ^ (n + 1) / (1 - x) < hi) :
    lo < -Real.log (1 - x) ∧ -Real.log (1 - x) < hi := by
  have hx' : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have test := Real.abs_log_sub_add_sum_range_le hx' n
  rw [abs_of_nonneg hx0] at test
  obtain ⟨hl', hh'⟩ := abs_le.mp test
  constructor <;> linarith

theorem log_two_window :
    0.69314718055990 < Real.log 2 ∧ Real.log 2 < 0.69314718056000 := by
  have hw :=
    log_window 49 (1 / 2) 0.69314718055990 0.69314718056000 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rwa [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg] at hw

theorem log_three_window :
    1.0986122886680 < Real.log 3 ∧ Real.log 3 < 1.0986122886683 := by
  have hw :=
    log_window 35 (1 / 3) 0.40546510810816 0.40546510810817 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [show (1 : ℝ) - 1 / 3 = (3 / 2)⁻¹ by norm_num, Real.log_inv, neg_neg] at hw
  have hsum : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    norm_num
  rw [hsum]
  obtain ⟨lo, hi⟩ := log_two_window
  obtain ⟨lo', hi'⟩ := hw
  constructor <;> linarith

theorem log_weight_window :
    2.9645749442036 < Real.log (U * T ^ 2) ∧ Real.log (U * T ^ 2) < 2.9645749442044 := by
  have hw :=
    log_window 24 (1 - 16 / (U * T ^ 2)) 0.19198622196414 0.19198622196415
      (by norm_num [U, T]) (by norm_num [U, T]) (by norm_num [Finset.sum_range_succ, U, T])
      (by norm_num [Finset.sum_range_succ, U, T])
  rw [show (1 : ℝ) - (1 - 16 / (U * T ^ 2)) = (U * T ^ 2 / 16)⁻¹ by norm_num [U, T],
    Real.log_inv, neg_neg] at hw
  have hsum : Real.log (U * T ^ 2) = 4 * Real.log 2 + Real.log (U * T ^ 2 / 16) := by
    have pow_log : Real.log ((2 : ℝ) ^ (4 : ℕ)) = 4 * Real.log 2 := by
      rw [Real.log_pow]
      norm_num
    rw [← pow_log, ← Real.log_mul
      (by norm_num : (2 : ℝ) ^ (4 : ℕ) ≠ 0)
      (by norm_num [U, T] : U * T ^ 2 / 16 ≠ 0)]
    congr 1
    ring
  rw [hsum]
  obtain ⟨lo, hi⟩ := log_two_window
  obtain ⟨lo', hi'⟩ := hw
  constructor <;> linarith

theorem log_crossing_num_window :
    1.030110527418 < Real.log (3 * rho) ∧ Real.log (3 * rho) < 1.030110527421 := by
  have hw :=
    log_window 31 (1 - 2 / (3 * rho)) 0.33696334685968 0.33696334685969
      (by norm_num [rho, J, U, T, Z]) (by norm_num [rho, J, U, T, Z])
      (by norm_num [Finset.sum_range_succ, rho, J, U, T, Z])
      (by norm_num [Finset.sum_range_succ, rho, J, U, T, Z])
  rw [show (1 : ℝ) - (1 - 2 / (3 * rho)) = (3 * rho / 2)⁻¹ by norm_num [rho, J, U, T, Z],
    Real.log_inv, neg_neg] at hw
  have hsum : Real.log (3 * rho) = Real.log 2 + Real.log (3 * rho / 2) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by norm_num [rho, J, U, T, Z] : 3 * rho / 2 ≠ 0)]
    congr 1
    ring
  rw [hsum]
  obtain ⟨lo, hi⟩ := log_two_window
  obtain ⟨lo', hi'⟩ := hw
  constructor <;> linarith

theorem log_crossing_den_window :
    1.684952262201 < Real.log ((9 / 4 : ℝ) * J * rho ^ 2) ∧
      Real.log ((9 / 4 : ℝ) * J * rho ^ 2) < 1.684952262206 := by
  let y : ℝ := (9 / 4 : ℝ) * J * rho ^ 2
  change 1.684952262201 < Real.log y ∧ Real.log y < 1.684952262206
  have hw :=
    log_window 31 (1 - 4 / y) 0.29865790108361 0.29865790108362
      (by norm_num [y, rho, J, U, T, Z]) (by norm_num [y, rho, J, U, T, Z])
      (by norm_num [Finset.sum_range_succ, y, rho, J, U, T, Z])
      (by norm_num [Finset.sum_range_succ, y, rho, J, U, T, Z])
  rw [show (1 : ℝ) - (1 - 4 / y) = (y / 4)⁻¹ by norm_num [y, rho, J, U, T, Z],
    Real.log_inv, neg_neg] at hw
  have hsum : Real.log y = 2 * Real.log 2 + Real.log (y / 4) := by
    have pow_log : Real.log ((2 : ℝ) ^ (2 : ℕ)) = 2 * Real.log 2 := by
      rw [Real.log_pow]
      norm_num
    rw [← pow_log, ← Real.log_mul
      (by norm_num : (2 : ℝ) ^ (2 : ℕ) ≠ 0)
      (by norm_num [y, rho, J, U, T, Z] : y / 4 ≠ 0)]
    congr 1
    ring
  rw [hsum]
  obtain ⟨lo, hi⟩ := log_two_window
  obtain ⟨lo', hi'⟩ := hw
  constructor <;> linarith

#print axioms log_two_window
#print axioms log_three_window
#print axioms log_weight_window
#print axioms log_crossing_num_window
#print axioms log_crossing_den_window

end Erdos406.Paper2
