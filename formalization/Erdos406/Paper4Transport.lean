import Erdos406.Paper4HalfSplit
import Erdos406.Paper4Units

namespace Erdos406

/-- Exponent representatives of the upper word form an affine progression. -/
theorem quartic_exponent_transport (r ell a : ℕ)
    (hlo : 1 ≤ ell) (hhi : ell ≤ r) (hs : r+1 ≤ 2*ell)
    (ha : a < 3^ell) (hua : a % 3 = 1) :
    ∃ s w : ℕ, s < 3^r ∧ w < 3^(r+1-ell) ∧ w % 3 ≠ 0 ∧
      ∀ b : ℕ, Nat.ModEq (3^(r+1))
        (4^(s+3^(ell-1)*w*b)) (a+3^ell*b) := by
  let q : ℕ := 3^(r+1)
  let m : ℕ := 3^(r+1-ell)
  have he : ell-1+1 = ell := by omega
  have he' : ell+(r+1-ell) = r+1 := by omega
  have hm : 0 < m := by dsimp [m]; positivity
  letI : NeZero m := ⟨hm.ne'⟩
  have hqa : a < q := ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨s, hs', hsa⟩ := (quartic_unit_residue_bijection r).2.2
    (show a < q ∧ a%3=1 from ⟨hqa, hua⟩)
  have hsa' : Nat.ModEq q (4^s) a := by
    change 4^s % q = a at hsa
    unfold Nat.ModEq
    rwa [Nat.mod_eq_of_lt hqa]
  obtain ⟨z, hz⟩ := Band.lift (ell-1)
  rw [he] at hz
  let u := 1+3*z
  change 4^(3^(ell-1)) = 1+3^ell*u at hz
  have hmodu : u % 3 = 1 := by simp [u]
  have hnu : ¬ 3 ∣ a*u := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hua, hmodu]
    decide
  have hcop : Nat.Coprime (a*u) m :=
    ((Nat.prime_three.coprime_iff_not_dvd).2 hnu).symm.pow_right _
  let unit := ZMod.unitOfCoprime (a*u) hcop
  let w := ((↑(unit⁻¹) : ZMod m)).val
  have hw : w < m := ZMod.val_lt _
  have hinv : Nat.ModEq m (a*u*w) 1 := by
    refine (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_
    rw [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
    change (↑unit : ZMod m) * ↑(unit⁻¹) = 1
    exact unit.val_inv
  have hwunit : w % 3 ≠ 0 := by
    intro h
    have d : 3 ∣ m := by
      exact pow_dvd_pow (3:ℕ) (by omega : 1 ≤ r+1-ell)
    have h' : (a*u*w)%3 = (1:ℕ)%3 := hinv.of_dvd d
    rw [Nat.mul_mod, h, mul_zero] at h'
    omega
  refine ⟨s, w, hs', hw, hwunit, ?_⟩
  intro b
  have hl := quartic_half_split r ell (w*b) hlo (by omega) hs
  rw [hz, Nat.add_sub_cancel_left] at hl
  have hsplit : (4:ℕ)^(s+3^(ell-1)*w*b) = 4^s * 4^(3^(ell-1)*(w*b)) := by
    rw [pow_add, Nat.mul_assoc (3^(ell-1)) w b]
  rw [hsplit]
  apply (hl.mul_left (4^s)).trans
  apply (hsa'.mul_right (1+3^ell*u*(w*b))).trans
  have H := (hinv.mul_right b).mul_left' (3^ell)
  have Hq : 3^ell*m = q := by dsimp [m,q]; rw [← pow_add, he']
  rw [Hq, one_mul] at H
  have eq : a*(1+3^ell*u*(w*b)) = a+3^ell*(a*u*w*b) := by ring
  rw [eq]
  exact H.add_left a

#print axioms quartic_exponent_transport
end Erdos406
