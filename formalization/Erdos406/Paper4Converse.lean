import Erdos406.Paper4HitFourier
import Erdos406.Paper4HitCounts

/-! Theorem 1(3): the triangular weight finds an actual first hit. -/

open Finset
open scoped BigOperators

namespace Erdos406

theorem quartic_finite_converse (k start N : ℕ)
    (hN : 14 * quarticD^k + 4 ≤ (N : ℝ)) :
    0 < firstHitCount k start N := by
  let m := ⌈(7/2:ℝ)*quarticD^k⌉₊
  let c : ℤ := (evenStart start : ℤ) + (m : ℤ) - 1
  have hd : 0 < quarticD := by unfold quarticD quadRho; positivity
  have hA : 0 < p4A^k := by unfold p4A quadRho; positivity
  have hreal : 0 < (7/2:ℝ)*quarticD^k := mul_pos (by norm_num) (pow_pos hd _)
  have hm : 1 ≤ m := Nat.one_le_ceil_iff.mpr hreal
  have hmCeil : (7/2:ℝ)*quarticD^k ≤ (m : ℝ) := Nat.le_ceil _
  have hmTop : (m : ℝ) < (7/2:ℝ)*quarticD^k+1 := Nat.ceil_lt_add_one hreal.le
  have hfit : 2*m-1 ≤ evenCount start N := by
    have h4 : 4*m ≤ N := by
      exact_mod_cast (show (4:ℝ)*(m:ℝ) ≤ (N:ℝ) by linarith)
    have hM := evenCount_ge start N
    omega
  have hDA : quarticD * (2/3 : ℝ) = p4A := by
    unfold quarticD p4A
    ring
  have hmain : (7/2 : ℝ)/3*p4A^k ≤ (m : ℝ)*(2/3:ℝ)^k/3 := by
    calc
      _ = ((7/2:ℝ)*quarticD^k)*(2/3:ℝ)^k/3 := by
        rw [mul_assoc (7/2:ℝ), ← mul_pow quarticD, hDA]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmCeil (by positivity)) (by norm_num)
  have ht := (abs_lt.mp (quartic_triangle_hit k m c hm)).1
  have hpositive : 0 < triangleHitTotal k m c := by linarith
  rw [triangleHitTotal_eq_sum] at hpositive
  have hsum : 0 < ∑ a ∈ range m, ∑ b ∈ range m,
      firstHitIndicator k (c + (a : ℤ) - (b : ℤ)) :=
    (div_pos_iff_of_pos_right (show 0 < (m : ℝ) by exact_mod_cast hm)).mp hpositive
  have hterm : ∃ a ∈ range m, ∃ b ∈ range m,
      0 < firstHitIndicator k (c + (a : ℤ) - (b : ℤ)) := by
    by_contra hnone
    push_neg at hnone
    exact (not_lt_of_ge (Finset.sum_nonpos fun a ha =>
      Finset.sum_nonpos fun b hb => hnone a ha b hb)) hsum
  obtain ⟨a, ha, b, hb, hbPos⟩ := hterm
  let y := c + (a : ℤ) - (b : ℤ)
  have haLt := mem_range.mp ha
  have hbLt := mem_range.mp hb
  have hyL : (evenStart start : ℤ) ≤ y := by dsimp [y,c]; omega
  have hyR : y < ((evenStart start + evenCount start N : ℕ) : ℤ) := by
    dsimp [y,c]
    push_cast
    omega
  have hyNat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have hmem : start ≤ 2*y.toNat ∧ 2*y.toNat < start+N := by
    apply (even_interval_mem_iff start N y.toNat).1
    omega
  have hv : 0 < firstHitIndicator k (y.toNat : ℤ) := by
    rwa [hyNat]
  unfold firstHitIndicator at hv
  rw [clean4_sub_succ_nat] at hv
  have hhit : bad k (2*y.toNat) ∧ ¬ bad (k+1) (2*y.toNat) := by
    by_contra hf
    simp [hf] at hv
  have htrit : ternaryDigit (2^(2*y.toNat)) (k+1) = 2 := by
    by_contra ht'
    exact hhit.2 (bad_succ_iff.mpr ⟨hhit.1,ht'⟩)
  exact (firstHitCount_pos_iff k start N).2 ⟨2*y.toNat,hmem.1,hmem.2,hhit.1,htrit⟩

theorem quadratic_finite_converse (k start N : ℕ)
    (hN : 14 * (3 * Real.sqrt (4/5:ℝ))^k + 4 ≤ (N : ℝ)) :
    0 < firstHitCount k start N := by
  have hd : quarticD ≤ 3 * Real.sqrt (4/5:ℝ) := by
    unfold quarticD
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by norm_num [quadRho])) (by norm_num)
  have hpow : quarticD^k ≤ (3 * Real.sqrt (4/5:ℝ))^k := by
    apply pow_le_pow_left₀ _ hd
    unfold quarticD
    positivity
  exact quartic_finite_converse k start N (by linarith)

#print axioms quartic_finite_converse
#print axioms quadratic_finite_converse

end Erdos406
