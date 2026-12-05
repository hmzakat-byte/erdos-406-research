import Erdos406.Paper4Normalize
import Erdos406.Paper4Aligned
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace Erdos406

/-- The largest admissible power of three gives the strict paper bound. -/
theorem block_from_count (k start N : ℕ) (alpha : ℝ)
    (hHalf : alpha < 1 / 2) (hN : 1 ≤ N)
    (hSmall : (unresolved k start N : ℝ) ≤
      (260/100 : ℝ) * (N : ℝ) ^ (1 - alpha))
    (hLarge : 3 ≤ (N : ℝ) ^ alpha) :
    ∃ j c : ℕ, let L : ℕ := 3^j
      (L : ℝ) ≤ (N : ℝ)^alpha/3 ∧
      (N : ℝ)^alpha/3 < ((3*L : ℕ) : ℝ) ∧
      (N : ℝ)^alpha/9 < (L : ℝ) ∧
      start ≤ c*L ∧ (c+1)*L ≤ start+N ∧
      ∀ n : ℕ, c*L ≤ n → n < (c+1)*L → ¬ bad k n := by
  classical
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let x := (N : ℝ)^alpha
  let y := (N : ℝ)^(1 - alpha)
  have hy : 0 < y := Real.rpow_pos_of_pos hn _
  have hx : 3 ≤ x := hLarge
  have product_eq : x * y = N := by
    dsimp [x,y]
    rw [← Real.rpow_add hn, show alpha + (1 - alpha) = 1 by ring,
      Real.rpow_one]
  let z := ⌊x/3⌋₊
  have hdiv : 0 ≤ x/3 := by linarith
  have hz : z ≠ 0 := by
    have h : 1 ≤ z := (Nat.le_floor_iff hdiv).mpr (by norm_num; linarith)
    omega
  let j := Nat.log 3 z
  let L : ℕ := 3^j
  have hL : 0 < L := by dsimp [L]; positivity
  have hLle : L ≤ z := Nat.pow_log_le_self 3 hz
  have L_le : (L : ℝ) ≤ x/3 :=
    (show (L : ℝ) ≤ z by exact_mod_cast hLle).trans (Nat.floor_le hdiv)
  have L_next : x/3 < ((3*L : ℕ) : ℝ) := by
    have h : z < 3*L := by
      simpa only [j, L, Nat.succ_eq_add_one, pow_succ, Nat.mul_comm] using
        Nat.lt_pow_succ_log_self (by decide : 1 < 3) z
    exact Nat.lt_of_floor_lt h
  have L_len : x/9 < (L : ℝ) := by
    push_cast at L_next
    linarith
  let B := unresolved k start N
  have hSmall' : (B : ℝ) ≤ (260/100 : ℝ) * y := hSmall
  have late : (L : ℝ) * B ≤ (260/300 : ℝ)*N := calc
    _ ≤ (L : ℝ)*((260/100 : ℝ)*y) := mul_le_mul_of_nonneg_left hSmall' (by positivity)
    _ ≤ (x/3)*((260/100 : ℝ)*y) := mul_le_mul_of_nonneg_right L_le (by positivity)
    _ = (260/300 : ℝ)*N := by
      calc
        _ = (260/300 : ℝ)*(x*y) := by ring
        _ = _ := by rw [product_eq]
  have loss : 2*(L-1) + L*B < N := by
    by_cases hOne : L = 1
    · have hlt : (B : ℝ) < N := by rw [hOne, Nat.cast_one, one_mul] at late; linarith
      simpa [hOne] using (show B < N by exact_mod_cast hlt)
    · have hj : 0 < j := Nat.pos_of_ne_zero (fun hj0 => hOne (by simp [L, hj0]))
      have L₃ : (3 : ℝ) ≤ L := by
        have h : 3 ≤ L := by
          calc
            3 = 3^1 := by decide
            _ ≤ 3^j := Nat.pow_le_pow_right (by decide) hj
        exact_mod_cast h
      have hx₉ : 9 ≤ x := by linarith
      have hn₁ : (1 : ℝ) < N := lt_of_le_of_ne (by exact_mod_cast hN) (fun he => by
        have he' : (N : ℝ) = 1 := he.symm
        have hx₁ : x = 1 := by simp [x, he']
        linarith)
      have greater : x < y := Real.rpow_lt_rpow_of_exponent_lt hn₁ (by linarith)
      have y₉ : 9 < y := hx₉.trans_lt greater
      have short : 2*(L : ℝ) < (2/27 : ℝ)*N := by
        have hmul := mul_lt_mul_of_pos_left y₉ (show 0 < x by linarith)
        rw [product_eq] at hmul
        linarith
      have hsub : ((L-1 : ℕ) : ℝ) ≤ L := by exact_mod_cast (Nat.sub_le L 1)
      have h : (2 : ℝ)*((L-1 : ℕ) : ℝ) + (L : ℝ)*B < N := by linarith
      exact_mod_cast h
  obtain ⟨c, hstart, hend, hclear⟩ :=
    aligned_block_from_loss (bad k) start N L hL loss
  exact ⟨j, c, L_le, L_next, L_len, hstart, hend, hclear⟩

/-- The aligned block bound at the paper's quartic depth. -/
theorem quartic_block_from_count (start N : ℕ) (hN : 1 ≤ N)
    (hSmall : (unresolved (quarticDepth N) start N : ℝ) ≤
      (260/100 : ℝ) * (N : ℝ) ^ (1 - quarticAlpha))
    (hLarge : 3 ≤ (N : ℝ) ^ quarticAlpha) :
    ∃ j c : ℕ, let L : ℕ := 3^j
      (L : ℝ) ≤ (N : ℝ)^quarticAlpha/3 ∧
      (N : ℝ)^quarticAlpha/3 < ((3*L : ℕ) : ℝ) ∧
      (N : ℝ)^quarticAlpha/9 < (L : ℝ) ∧
      start ≤ c*L ∧ (c+1)*L ≤ start+N ∧
      ∀ n : ℕ, c*L ≤ n → n < (c+1)*L → ¬ bad (quarticDepth N) n :=
  block_from_count (quarticDepth N) start N quarticAlpha quarticAlpha_bounds.2 hN hSmall hLarge

#print axioms block_from_count
#print axioms quartic_block_from_count
end Erdos406
