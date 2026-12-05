import Erdos406.Paper4PrimitiveProduct
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

namespace Erdos406

noncomputable section

/-- The next leading digit of the normalized 3-adic phase. -/
def phaseChild (i : ℕ) (w : ℤ) : Fin 3 :=
  ⟨((w / (3 : ℤ)^i) % 3).toNat, by
    have hu := Int.emod_lt_of_pos (w / (3 : ℤ)^i) (by decide : (0 : ℤ) < 3)
    omega⟩

private theorem phase_remainder_succ (i : ℕ) (w : ℤ) :
    w % (3 : ℤ)^(i+1) = w % (3 : ℤ)^i + (3 : ℤ)^i * ((w / (3 : ℤ)^i) % 3) := by
  rw [pow_succ]
  let m := (3 : ℤ)^i
  change w % (m*3) = w%m + m*((w/m)%3)
  have hm : 0 < m := by dsimp [m]; positivity
  have hremainder := Int.emod_lt_of_pos w hm
  have hdigit := Int.emod_lt_of_pos (w/m) (by decide : (0 : ℤ) < 3)
  have hnonneg : 0 ≤ w%m + m*((w/m)%3) :=
    add_nonneg (Int.emod_nonneg _ hm.ne')
      (mul_nonneg hm.le (Int.emod_nonneg _ (by decide)))
  have hlt : w%m + m*((w/m)%3) < m*3 := by
    calc
      _ < m + m*((w/m)%3) := add_lt_add_right hremainder _
      _ = m * (((w/m)%3) + 1) := by ring
      _ ≤ m*3 := mul_le_mul_of_nonneg_left (by omega) hm.le
  have hmod : Int.ModEq (m*3) (w%m + m*((w/m)%3)) w := by
    have hh := (Int.mod_modEq (w/m) 3).mul_left' (c := m)
    simpa only [Int.emod_add_ediv] using hh.add_left (w%m)
  exact ((Int.emod_eq_of_lt hnonneg hlt).symm.trans hmod.eq).symm

/-- Increasing the depth appends one trit at the front of the normalized phase. -/
theorem phasePrefix_succ (i : ℕ) (w : ℤ) :
    phasePrefix (i+1) w = child (phasePrefix i w) (phaseChild i w) := by
  have hdigit : (0 : ℤ) ≤ (w / (3 : ℤ)^i) % 3 := Int.emod_nonneg _ (by decide)
  have hcast : ((phaseChild i w).val : ℝ) = (((w / (3 : ℤ)^i) % 3 : ℤ) : ℝ) := by
    change ((((w / (3 : ℤ)^i) % 3).toNat : ℕ) : ℝ) = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hdigit]
  unfold phasePrefix child
  rw [phase_remainder_succ, pow_succ (3 : ℝ), hcast]
  push_cast
  have hm : (3 : ℝ)^i ≠ 0 := by positivity
  field_simp [hm]
  ring

theorem phasePrefix_mem (i : ℕ) (w : ℤ) : phasePrefix i w ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : (0 : ℤ) < (3 : ℤ)^i := by positivity
  have h0 := Int.emod_nonneg w hm.ne'
  have h1 := (Int.emod_lt_of_pos w hm).le
  have hmR : (0 : ℝ) < (3 : ℝ)^i := by positivity
  unfold phasePrefix
  exact ⟨div_nonneg (by exact_mod_cast h0) hmR.le,
    (div_le_one hmR).mpr (by exact_mod_cast h1)⟩

theorem phasePrefix_eq_iff (i : ℕ) (w w' : ℤ) :
    phasePrefix i w = phasePrefix i w' ↔ Int.ModEq ((3 : ℤ)^i) w w' := by
  unfold phasePrefix Int.ModEq
  rw [div_left_inj' (show (3 : ℝ)^i ≠ 0 by positivity)]
  exact Int.cast_inj

private theorem mul_modEq_three_pow_iff (i : ℕ) {t w w' : ℤ} (ht : ¬ (3 : ℤ) ∣ t) :
    Int.ModEq ((3 : ℤ)^i) (t*w) (t*w') ↔ Int.ModEq ((3 : ℤ)^i) w w' := by
  have hc : Nat.Coprime 3 t.natAbs :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => ht (Int.natCast_dvd.mpr h))
  have hg : Int.gcd ((3 : ℤ)^i) t = 1 := by
    change Nat.gcd ((3 : ℤ)^i).natAbs t.natAbs = 1
    rw [Int.natAbs_pow]
    exact (hc.symm.pow_right i).symm.gcd_eq_one
  constructor
  · intro h
    have H := Int.ModEq.cancel_left_div_gcd (show (0 : ℤ) < (3 : ℤ)^i by positivity) h
    simpa only [hg, Nat.cast_one, Int.ediv_one] using H
  · exact fun h => h.mul_left t

private theorem inverse_modEq_iff {q U a b u v : ℕ}
    (ha : Nat.ModEq q (a*U*u) 1) (hb : Nat.ModEq q (b*U*v) 1) :
    Nat.ModEq q u v ↔ Nat.ModEq q a b := by
  constructor
  · intro h
    calc
      a ≡ (b*U*v)*a [MOD q] := by simpa only [one_mul] using hb.symm.mul_right a
      _ ≡ (a*U*u)*b [MOD q] := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h.symm.mul_left (a*b*U)
      _ ≡ b [MOD q] := by simpa only [one_mul] using ha.mul_right b
  · intro h
    calc
      u ≡ (b*U*v)*u [MOD q] := by simpa only [one_mul] using hb.symm.mul_right u
      _ ≡ (a*U*u)*v [MOD q] := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h.symm.mul_left (u*v*U)
      _ ≡ v [MOD q] := by simpa only [one_mul] using ha.mul_right v

/-- Inverting a unit, then multiplying by a primitive frequency, preserves every prefix. -/
theorem phasePrefix_inverse_modEq {h i U a b u v : ℕ} {t : ℤ} (hi : i ≤ h)
    (ht : ¬ (3 : ℤ) ∣ t)
    (ha : Nat.ModEq (3^h) (a*U*u) 1) (hb : Nat.ModEq (3^h) (b*U*v) 1) :
    phasePrefix i (t*(u : ℤ)) = phasePrefix i (t*(v : ℤ)) ↔ Nat.ModEq (3^i) a b := by
  have hcast : Int.ModEq ((3 : ℤ)^i) (u : ℤ) (v : ℤ) ↔ Nat.ModEq (3^i) u v := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Int.natCast_modEq_iff (a := u) (b := v) (n := 3^i))
  rw [phasePrefix_eq_iff, mul_modEq_three_pow_iff i ht, hcast]
  exact inverse_modEq_iff (ha.of_dvd (pow_dvd_pow _ hi)) (hb.of_dvd (pow_dvd_pow _ hi))

/-- The two clean lifts of a prefix give distinct children of its phase. -/
theorem phasePrefix_children {h i U a u v : ℕ} {t : ℤ} (hi : i+1 ≤ h)
    (ht : ¬ (3 : ℤ) ∣ t)
    (ha : Nat.ModEq (3^h) (a*U*u) 1) (hb : Nat.ModEq (3^h) ((a+3^i)*U*v) 1) :
    ∃ d e : Fin 3, d ≠ e ∧
      phasePrefix (i+1) (t*(u : ℤ)) = child (phasePrefix i (t*(u : ℤ))) d ∧
      phasePrefix (i+1) (t*(v : ℤ)) = child (phasePrefix i (t*(u : ℤ))) e := by
  have hp := (phasePrefix_inverse_modEq (i := i) (by omega) ht ha hb).2
    ((Nat.add_modEq_right (a := a) (n := 3^i)).symm)
  let d := phaseChild i (t*(u : ℤ))
  let e := phaseChild i (t*(v : ℤ))
  have hd : phasePrefix (i+1) (t*(u : ℤ)) = child (phasePrefix i (t*(u : ℤ))) d :=
    phasePrefix_succ _ _
  have he : phasePrefix (i+1) (t*(v : ℤ)) = child (phasePrefix i (t*(u : ℤ))) e := by
    rw [hp]
    exact phasePrefix_succ _ _
  refine ⟨d, e, ?_, hd, he⟩
  intro hde
  have hm := (phasePrefix_inverse_modEq hi ht ha hb).mp
    (hd.trans ((congrArg (child _) hde).trans he.symm))
  have hz : Nat.ModEq (3^(i+1)) 0 (3^i) := by
    exact (Nat.ModEq.refl a).add_left_cancel (by simpa only [add_zero] using hm)
  have hdiv : (3^i*3 : ℕ) ∣ 3^i := by
    simpa only [pow_succ] using Nat.modEq_zero_iff_dvd.mp hz.symm
  have hsmall : (3^i*3 : ℕ) ≤ 3^i := Nat.le_of_dvd (by positivity) hdiv
  have hpw : (0 : ℕ) < 3^i := by positivity
  omega

theorem phasePrefix_one {w : ℤ} (hw : ¬ (3 : ℤ) ∣ w) :
    phasePrefix 1 w = 1/3 ∨ phasePrefix 1 w = 2/3 := by
  have hn := Int.emod_nonneg w (by decide : (3 : ℤ) ≠ 0)
  have hl := Int.emod_lt_of_pos w (by decide : (0 : ℤ) < 3)
  have hne : w % 3 ≠ 0 := fun h => hw (Int.dvd_iff_emod_eq_zero.mpr h)
  rcases (show w % 3 = 1 ∨ w % 3 = 2 by omega) with h | h
  · left
    norm_num [phasePrefix, h]
  · right
    norm_num [phasePrefix, h]

theorem phasePrefix_one_of_inverse {h U a u : ℕ} {t : ℤ} (hi : 1 ≤ h)
    (ht : ¬ (3 : ℤ) ∣ t) (ha : Nat.ModEq (3^h) (a*U*u) 1) :
    phasePrefix 1 (t*(u : ℤ)) = 1/3 ∨ phasePrefix 1 (t*(u : ℤ)) = 2/3 := by
  have h3 : Nat.ModEq 3 (a*U*u) 1 :=
    ha.of_dvd (by simpa only [pow_one] using pow_dvd_pow (3 : ℕ) hi)
  have hu : ¬ (3 : ℕ) ∣ u := by
    intro hud
    have hz : Nat.ModEq 3 (a*U*u) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hud _)
    exact (by decide : ¬ Nat.ModEq 3 1 0) (h3.symm.trans hz)
  apply phasePrefix_one
  intro hdiv
  have hh : Int.ModEq ((3 : ℤ)^1) (t*(u : ℤ)) (t*0) := by
    simpa only [pow_one, mul_zero] using Int.modEq_zero_iff_dvd.mpr hdiv
  have hz := (mul_modEq_three_pow_iff 1 ht).mp hh
  have hzu : (3 : ℤ) ∣ (u : ℤ) :=
    Int.modEq_zero_iff_dvd.mp (by simpa only [pow_one] using hz)
  exact hu (Int.natCast_dvd_natCast.mp hzu)

theorem phasePrefix_one_cos {x : ℝ} (hx : x = 1/3 ∨ x = 2/3) :
    |Real.cos (Real.pi*x)| = 1/2 := by
  rcases hx with rfl | rfl
  · rw [show Real.pi*(1/3) = Real.pi/3 by ring, Real.cos_pi_div_three]
    norm_num
  · rw [show Real.pi*(2/3) = Real.pi - Real.pi/3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num

end

#print axioms phasePrefix_succ
#print axioms phasePrefix_mem
#print axioms phasePrefix_eq_iff
#print axioms phasePrefix_inverse_modEq
#print axioms phasePrefix_children
#print axioms phasePrefix_one
#print axioms phasePrefix_one_of_inverse
#print axioms phasePrefix_one_cos

end Erdos406
