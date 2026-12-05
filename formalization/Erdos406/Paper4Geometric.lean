import Erdos406.Definitions
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

open scoped BigOperators

namespace Erdos406

/-- Exact error constant after summing the reduced denominators. -/
theorem quartic_geometric (k : ℕ) :
    (2/3 : ℝ)*p4Beta *
      (∑ r ∈ Finset.Icc 1 k, (2/3 : ℝ)^(k-r)*p4A^r) <
    (794/1000 : ℝ)*p4A^k := by
  have ha : (1785/1000 : ℝ) ≤ p4A := by
    have hh : (1785/2000 : ℝ) ≤ Real.sqrt quadRho := by
      apply Real.le_sqrt_of_sq_le
      norm_num [quadRho]
    unfold p4A
    linarith
  have hb : p4Beta ≤ 746/1000 := by norm_num [p4Beta, f4, quadRho, min_def]
  have hc : (2/3 : ℝ)*(794/1000) + (2/3 : ℝ)*p4Beta*p4A ≤ (794/1000 : ℝ)*p4A := by
    have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ p4A by linarith)
    nlinarith
  let S := fun k : ℕ => ∑ r ∈ Finset.Icc 1 k, (2/3 : ℝ)^(k-r)*p4A^r
  change (2/3 : ℝ)*p4Beta*S k < _
  induction k with
  | zero => norm_num [S]
  | succ k ih =>
    have he : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k+1 ∉ Finset.Icc 1 k := by simp
    have hS : S (k+1) = (2/3 : ℝ)*S k+p4A^(k+1) := by
      dsimp [S]
      rw [he, Finset.sum_insert hnot]
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (Finset.mem_Icc.mp hr).2
      rw [show k+1-r = (k-r)+1 by omega, pow_succ]
      ring
    rw [hS]
    calc
      _ = (2/3 : ℝ)*((2/3 : ℝ)*p4Beta*S k)+(2/3 : ℝ)*p4Beta*p4A^(k+1) := by ring
      _ < (2/3 : ℝ)*((794/1000 : ℝ)*p4A^k)+(2/3 : ℝ)*p4Beta*p4A^(k+1) :=
        add_lt_add_right (mul_lt_mul_of_pos_left ih (by norm_num)) _
      _ = ((2/3 : ℝ)*(794/1000)+(2/3 : ℝ)*p4Beta*p4A)*p4A^k := by rw [pow_succ]; ring
      _ ≤ _ := by
        rw [pow_succ]
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith : 0 ≤ p4A) k)

#print axioms quartic_geometric
end Erdos406
