import Erdos406.Paper2Logs
import Mathlib.Data.Real.Irrational
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A logarithmic interval that guarantees a prescribed leading ternary word. -/

namespace Erdos406

noncomputable def endAlpha : ℝ := Real.log 4 / Real.log 3

private theorem log3_pos : 0 < Real.log 3 :=
  Real.log_pos (by norm_num)

/-- An equality of the two logarithmic slopes would equate an even power
of four with an odd power of three (parity here refers to the values). -/
theorem endAlpha_irr : Irrational endAlpha := by
  rintro ⟨q, hq⟩
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hl := log3_pos
  have hf : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold endAlpha at hq
  rw [Rat.cast_def, div_eq_div_iff hd.ne' hl.ne'] at hq
  have hp : 0 < (q.num : ℝ) * Real.log 3 := hq.symm ▸ mul_pos hf hd
  have hnum : 0 < q.num := by
    exact_mod_cast (pos_of_mul_pos_left hp hl.le)
  have hn : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  have he : (3 : ℝ)^q.num.toNat = (4 : ℝ)^q.den := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow, hn, hq, mul_comm (Real.log 4)]
  have he' : (3 : ℕ)^q.num.toNat = 4^q.den := by exact_mod_cast he
  have ho : Odd ((3 : ℕ)^q.num.toNat) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  rw [he'] at ho
  exact (Nat.not_even_iff_odd.mpr ho)
    ((show Even (4 : ℕ) from ⟨2, rfl⟩).pow_of_ne_zero q.den_pos.ne')

private theorem arc_width (h : ℕ) (a : ℝ) (ha : 0 < a)
    (hu : a + 1 ≤ (3 : ℝ)^(h+1)) :
    3 / (10 * (3 : ℝ)^h) <
      Real.log (a+1) / Real.log 3 - Real.log a / Real.log 3 := by
  have hl := log3_pos
  have hlog : Real.log 3 < 10/9 := by linarith [Paper2.log_three_window.2]
  have hpos : 0 < a+1 := by linarith
  have hdiff : 0 < Real.log (a+1) - Real.log a :=
    sub_pos.mpr (Real.log_lt_log ha (by linarith))
  have hbound := Real.log_le_sub_one_of_pos (div_pos ha hpos)
  rw [Real.log_div ha.ne' hpos.ne', le_sub_iff_add_le, le_div_iff₀ hpos] at hbound
  rw [pow_succ] at hu
  rw [← sub_div, div_lt_div_iff₀ (by positivity) hl]
  linarith only [hlog, hbound, mul_le_mul_of_nonneg_left hu hdiff.le]

private theorem shift_large (s h A : ℕ) (z : ℤ)
    (hb : A < 3^(h+1)) (hs : 3^(2*(h+1)-1) ≤ 4^s)
    (hu : (s:ℝ) * Real.log 4 - (z:ℝ) * Real.log 3 < Real.log ((A:ℝ)+1)) :
    (h:ℤ)+1 ≤ z := by
  have hA : (A:ℝ)+1 ≤ (3:ℝ)^(h+1) := by
    exact_mod_cast Nat.succ_le_of_lt hb
  rw [show 2*(h+1)-1 = 2*h+1 by omega] at hs
  have hs' : (3:ℝ)^(2*h+1) ≤ (4:ℝ)^s := by exact_mod_cast hs
  have hlow := Real.log_le_log (by positivity) hs'
  have hhigh := Real.log_le_log (by positivity) hA
  rw [Real.log_pow, Real.log_pow] at hlow
  rw [Real.log_pow] at hhigh
  push_cast at hlow hhigh
  have hz : (h:ℝ) < (z:ℝ) := by
    apply (mul_lt_mul_iff_of_pos_right log3_pos).mp
    linarith only [hlow, hhigh, hu]
  have : (h:ℤ) < z := by exact_mod_cast hz
  omega

private theorem quotient_of_logs (s j A : ℕ) (ha : 0 < (A:ℝ))
    (hl : Real.log (A:ℝ) ≤ (s:ℝ)*Real.log 4 - (j:ℝ)*Real.log 3)
    (hu : (s:ℝ)*Real.log 4 - (j:ℝ)*Real.log 3 < Real.log ((A:ℝ)+1)) :
    4^s / 3^j = A := by
  have hlo : (A:ℝ) * 3^j ≤ (4:ℝ)^s := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul ha.ne' (by positivity), Real.log_pow, Real.log_pow]
    linarith only [hl]
  have hhi : (4:ℝ)^s < ((A:ℝ)+1) * 3^j := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    linarith only [hu]
  have h₁ : A ≤ 4^s / 3^j := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact_mod_cast hlo
  have h₂ : 4^s / 3^j < A + 1 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact_mod_cast hhi
  omega

/-- A phase in the stated arc fixes the leading word. The size hypothesis
also keeps the leading word disjoint from the last h+1 positions. -/
theorem head_arc (h A : ℕ) (ha : 3^h ≤ A) (hb : A < 3^(h+1)) :
    ∃ l u : ℝ, 3 / (10 * (3:ℝ)^h) < u - l ∧
      ∀ (s : ℕ) (z : ℤ), 3^(2*(h+1)-1) ≤ 4^s →
        l ≤ (s:ℝ)*endAlpha - z → (s:ℝ)*endAlpha - z < u →
        ∃ j : ℕ, h+1 ≤ j ∧ 4^s / 3^j = A := by
  have hA : 0 < (A:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℕ) < 3^h) ha)
  have hh : (A:ℝ)+1 ≤ (3:ℝ)^(h+1) := by
    exact_mod_cast Nat.succ_le_of_lt hb
  refine ⟨_, _, arc_width h A hA hh, ?_⟩
  intro s z hs hlo hhi
  have hphase : (s:ℝ)*endAlpha - z =
      ((s:ℝ)*Real.log 4 - (z:ℝ)*Real.log 3) / Real.log 3 := by
    rw [endAlpha, ← mul_div_assoc, sub_div, mul_div_cancel_right₀ _ log3_pos.ne']
  rw [hphase, div_le_div_iff_of_pos_right log3_pos] at hlo
  rw [hphase, div_lt_div_iff_of_pos_right log3_pos] at hhi
  have hz := shift_large s h A z hb hs hhi
  have hj : (z.toNat:ℝ) = (z:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
  refine ⟨z.toNat, by omega, quotient_of_logs s z.toNat A hA ?_ ?_⟩
  · rwa [hj]
  · rwa [hj]

#print axioms endAlpha_irr
#print axioms head_arc

end Erdos406
