import Erdos406.Paper2Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

namespace Erdos406.Paper2

open Finset

theorem exceptional_positions (L r : ℕ) (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    (∑ j ∈ Finset.range (r + 1), (L.choose j : ℝ)) ≤ (1 + x) ^ L / x ^ r := by
  rw [le_div_iff₀ (pow_pos hx _), sum_mul]
  calc
    (∑ j ∈ range (r + 1), (L.choose j : ℝ) * x ^ r) ≤
        ∑ j ∈ range (r + 1), (L.choose j : ℝ) * x ^ j := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hx.le hx1 (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
    _ ≤ ∑ j ∈ range (L + 1), (L.choose j : ℝ) * x ^ j := by
      by_cases hr : r ≤ L
      · apply sum_le_sum_of_subset_of_nonneg (range_subset.mpr (Nat.succ_le_succ hr))
        intro j _ _
        positivity
      · apply le_of_eq
        symm
        apply sum_subset (range_subset.mpr (by omega))
        intro j hj hnot
        have hlarge : L < j := by
          rw [mem_range] at hnot
          omega
        simp [Nat.choose_eq_zero_of_lt hlarge]
    _ = (1 + x) ^ L := by
      rw [add_comm 1 x, add_pow]
      simp [mul_comm]

#print axioms exceptional_positions

end Erdos406.Paper2
