import Erdos406.Paper4Transport
import Erdos406.Paper4MassOrthogonality
import Mathlib.RingTheory.Int.Basic

namespace Erdos406

open Paper4MassAux

/-- Adding upper-word parameters corresponds to multiplying the principal units. -/
theorem quartic_upper_add (r ell x y : ℕ) (hs : r+1 ≤ 2*ell) :
    Nat.ModEq (3^(r+1)) ((1+3^ell*x)*(1+3^ell*y))
      (1+3^ell*(x+y)) := by
  let q := (3 : ℕ)^(r+1)
  have hdiv : q ∣ ((3 : ℕ)^ell)^2 := by
    rw [← pow_mul, mul_comm ell 2]
    exact pow_dvd_pow (3 : ℕ) hs
  have hz : ((3 : ZMod q)^ell)^2 = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 hdiv
  refine (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_
  push_cast
  change (1+(3:ZMod q)^ell*x)*(1+(3:ZMod q)^ell*y) =
    1+(3:ZMod q)^ell*(x+y)
  calc
    _ = 1+(3:ZMod q)^ell*(x+y) + ((3:ZMod q)^ell)^2*x*y := by ring
    _ = _ := by rw [hz, zero_mul, zero_mul, add_zero]

/-- The upper-word map descends to residues modulo the length of the upper word. -/
theorem quartic_upper_congr (r ell x y : ℕ) (hlo : ell ≤ r+1)
    (hxy : Nat.ModEq (3^(r+1-ell)) x y) :
    Nat.ModEq (3^(r+1)) (1+3^ell*x) (1+3^ell*y) := by
  have H := (hxy.mul_left' (3^ell)).add_left 1
  rwa [← pow_add, show ell+(r+1-ell) = r+1 by omega] at H

/-- The kernel of the existing exponential character is the modulus. -/
theorem cExp_eq_one_iff_dvd (q : ℕ) (hq : 0 < q) (x : ℤ) :
    cExp q x = 1 ↔ (q : ℤ) ∣ x := by
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hA : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero
  rw [cExp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hh := (div_eq_iff hqc).mp hz
    have hh' : (x : ℂ) = (q : ℂ) * (z : ℂ) := by
      apply mul_left_cancel₀ hA
      rw [hh]
      ring
    exact_mod_cast hh'
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    push_cast
    apply (div_eq_iff hqc).2
    ring

theorem cExp_eq_iff_modEq (q : ℕ) (hq : 0 < q) (x y : ℤ) :
    cExp q x = cExp q y ↔ Int.ModEq (q : ℤ) x y := by
  rw [Int.modEq_iff_dvd, ← cExp_eq_one_iff_dvd q hq]
  have h := cExp_add q x (y-x)
  rw [show x+(y-x) = y by ring] at h
  constructor
  · intro he
    have hx : cExp q x ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ hx
    rw [← h, mul_one, he]
  · intro he
    rw [he, mul_one] at h
    exact h.symm

theorem cExp_congr {q : ℕ} (hq : 0 < q) {x y : ℤ}
    (h : Int.ModEq (q : ℤ) x y) : cExp q x = cExp q y :=
  (cExp_eq_iff_modEq q hq x y).2 h

/-- Primitive frequencies separate distinct exponent classes modulo a power of three. -/
theorem cExp_prime_faithful (r : ℕ) (t x y : ℤ) (ht : ¬ (3 : ℤ) ∣ t) :
    cExp (3^r) (t*x) = cExp (3^r) (t*y) ↔ Int.ModEq ((3 : ℤ)^r) x y := by
  rw [cExp_eq_iff_modEq _ (by positivity)]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · intro h
    rw [Int.modEq_iff_dvd] at h ⊢
    rw [← mul_sub] at h
    exact ((Int.prime_three.coprime_iff_not_dvd.2 ht).pow_left).dvd_of_dvd_mul_left h
  · exact fun h => h.mul_left t

/-- Common scaling of the modulus and argument leaves the exponential unchanged. -/
theorem cExp_scale (d q : ℕ) (hd : d ≠ 0) (x : ℤ) :
    cExp (d*q) ((d : ℤ)*x) = cExp q x := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  simp only [cExp, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  rw [show 2*(Real.pi:ℂ)*Complex.I*((d:ℂ)*x) =
    (d:ℂ)*(2*(Real.pi:ℂ)*Complex.I*x) by ring, mul_div_mul_left _ _ hd']

/-- The phase on an affine exponent progression factors through the upper modulus. -/
theorem quartic_split_phase (r ell s w b : ℕ) (t : ℤ)
    (hlo : 1 ≤ ell) (hhi : ell ≤ r+1) :
    cExp (3^r) (t * ((s+3^(ell-1)*w*b : ℕ) : ℤ)) =
      cExp (3^r) (t*(s:ℤ)) * cExp (3^(r+1-ell)) ((t*(w:ℤ))*(b:ℤ)) := by
  push_cast
  rw [mul_add, cExp_add]
  congr 1
  have he : (ell-1)+(r+1-ell) = r := by omega
  let d := (3 : ℕ)^(ell-1)
  rw [show (3:ℕ)^r = d*3^(r+1-ell) by dsimp [d]; rw [← pow_add, he]]
  have hd : (d : ℤ) = 3^(ell-1) := by simp [d]
  rw [← hd, show t*((d:ℤ)*w*b) = (d:ℤ)*(t*w*b) by ring]
  exact cExp_scale d _ (by dsimp [d]; positivity) _

/-- The upper-word map from additive residues into the units. -/
def quarticUpperHom (r ell : ℕ) (hlo : 1 ≤ ell) (hhi : ell ≤ r+1)
    (hs : r+1 ≤ 2*ell) :
    Multiplicative (ZMod (3^(r+1-ell))) →* (ZMod (3^(r+1)))ˣ := by
  let m := (3 : ℕ)^(r+1-ell)
  letI : NeZero m := ⟨by dsimp [m]; positivity⟩
  let F (z : ZMod m) :=
    ZMod.unitOfCoprime (1+3^ell*z.val)
      (show Nat.Coprime (1+3^ell*z.val) (3^(r+1)) from by
        apply Nat.Coprime.pow_right
        apply Nat.Coprime.symm
        apply Nat.prime_three.coprime_iff_not_dvd.2
        intro hc
        have hd : (3:ℕ) ∣ 3^ell * z.val :=
          (pow_dvd_pow (3:ℕ) hlo).mul_right _
        have hh : (3:ℕ) ∣ 1 := (Nat.dvd_add_iff_left hd).2 hc
        norm_num at hh)
  change Multiplicative (ZMod m) →* (ZMod (3^(r+1)))ˣ
  refine { toFun := fun z => F z.toAdd, map_one' := ?_, map_mul' := ?_ }
  · apply Units.ext
    change ((1+3^ell*(0 : ZMod m).val : ℕ) : ZMod (3^(r+1))) = 1
    simp
  · intro x y
    apply Units.ext
    change ((1+3^ell*(x.toAdd+y.toAdd).val : ℕ) : ZMod (3^(r+1))) =
      ((1+3^ell*x.toAdd.val : ℕ) : ZMod (3^(r+1))) *
        ((1+3^ell*y.toAdd.val : ℕ) : ZMod (3^(r+1)))
    rw [← Nat.cast_mul]
    apply (ZMod.eq_iff_modEq_nat _).2
    have hm : Nat.ModEq m (x.toAdd + y.toAdd).val (x.toAdd.val+y.toAdd.val) := by
      rw [ZMod.val_add]
      exact Nat.mod_modEq _ _
    exact (quartic_upper_congr r ell _ _ hhi hm).trans
      (quartic_upper_add r ell _ _ hs).symm

/-- Two powers of four describe the same principal unit exactly at equal exponent classes. -/
theorem quartic_pow_modEq_iff (r x y : ℕ) :
    Nat.ModEq (3^(r+1)) (4^x) (4^y) ↔ Nat.ModEq (3^r) x y := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  let g : ZMod (3^(r+1)) := 4
  have hg : orderOf g = 3^r := quartic_order r
  have hf : IsOfFinOrder g := orderOf_pos_iff.1 (by rw [hg]; positivity)
  change g^x = g^y ↔ _
  rw [hf.pow_eq_pow_iff_modEq, hg]

/-- Multiplication of principal units is multiplication of phases in exponent coordinates. -/
theorem quartic_character_mul (r x y z : ℕ) (t : ℤ)
    (hz : Nat.ModEq (3^(r+1)) (4^z) (4^x*4^y)) :
    cExp (3^r) (t*(z:ℤ)) =
      cExp (3^r) (t*(x:ℤ)) * cExp (3^r) (t*(y:ℤ)) := by
  rw [← pow_add] at hz
  have hm := (quartic_pow_modEq_iff r z (x+y)).1 hz
  have hZ := (Int.natCast_modEq_iff).2 hm
  rw [← cExp_add, ← mul_add, ← Int.natCast_add]
  exact cExp_congr (by positivity) (hZ.mul_left t)

/-- The upper subgroup phase is an additive character with primitive frequency. -/
theorem quartic_upper_character (r ell U : ℕ) (t : ℤ)
    (hlo : 1 ≤ ell) (hhi : ell ≤ r) (hs : r+1 ≤ 2*ell)
    (hU : 4^(3^(ell-1)) = 1+3^ell*U) (hUnit : U % 3 = 1) (ht : ¬ (3 : ℤ) ∣ t) :
    ∃ v : ℤ, ¬ (3 : ℤ) ∣ v ∧ ∀ z b : ℕ,
      Nat.ModEq (3^(r+1)) (4^z) (1+3^ell*b) →
      cExp (3^r) (t*(z:ℤ)) = cExp (3^(r+1-ell)) (v*(b:ℤ)) := by
  have ha : 1 < (3 : ℕ)^ell := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) (by omega)
  obtain ⟨s,w,_,_,hinv,hb⟩ := quartic_exponent_transport_of_lift r ell 1 U
    hlo hhi hs ha (by decide) hU hUnit
  have hs0 : Nat.ModEq (3^r) s 0 := by
    apply (quartic_pow_modEq_iff r s 0).1
    simpa using hb 0
  have hmod : 3 ∣ (3 : ℕ)^(r+1-ell) :=
    pow_dvd_pow 3 (show 1 ≤ r+1-ell by omega)
  have hw : ¬ 3 ∣ w := by
    intro hd
    have H := hinv.of_dvd hmod
    change (1*U*w)%3 = 1%3 at H
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    rw [Nat.mul_mod, hd, mul_zero] at H
    omega
  refine ⟨t*w, ?_, ?_⟩
  · intro h
    rcases Int.prime_three.dvd_mul.mp h with h | h
    · exact ht h
    · exact hw (by exact_mod_cast h)
  · intro z b hz
    have he := (quartic_pow_modEq_iff r _ _).mp (hz.trans (hb b).symm)
    have hZ := (Int.natCast_modEq_iff).2 he
    have hsZ := (Int.natCast_modEq_iff).2 hs0
    rw [cExp_congr (by positivity) (hZ.mul_left t), quartic_split_phase r ell s w b t hlo (by omega),
      cExp_congr (by positivity) (hsZ.mul_left t)]
    simp [cExp_zero]

#print axioms quartic_upper_add
#print axioms quartic_upper_congr
#print axioms cExp_eq_one_iff_dvd
#print axioms cExp_eq_iff_modEq
#print axioms cExp_congr
#print axioms cExp_prime_faithful
#print axioms cExp_scale
#print axioms quartic_split_phase
#print axioms quarticUpperHom
#print axioms quartic_pow_modEq_iff
#print axioms quartic_character_mul
#print axioms quartic_upper_character

end Erdos406
