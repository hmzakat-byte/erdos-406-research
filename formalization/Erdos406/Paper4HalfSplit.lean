import Erdos406.Paper1Lookup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos406

/-- At the half split, the square of the multiplier increment vanishes. -/
theorem quartic_half_split (r ell v : ℕ) (hlo : 1 ≤ ell)
    (_hhi : ell ≤ r+1) (hs : r+1 ≤ 2*ell) :
    Nat.ModEq (3^(r+1)) (4^(3^(ell-1)*v))
      (1+(4^(3^(ell-1))-1)*v) := by
  obtain ⟨z, hz⟩ := Band.lift (ell-1)
  have he : ell-1+1 = ell := by omega
  rw [he] at hz
  let a := (3:ℕ)^ell*(1+3*z)
  change 4^(3^(ell-1)) = 1+a at hz
  rw [pow_mul, hz, Nat.add_sub_cancel_left]
  refine (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_
  push_cast
  let q := (3:ℕ)^(r+1)
  have ha : q ∣ a^2 := by
    dsimp [a,q]
    rw [mul_pow, ← pow_mul, mul_comm ell 2]
    exact (pow_dvd_pow (3:ℕ) hs).mul_right _
  have hzero : (a : ZMod q)^2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr ha
  change (1+(a : ZMod q))^v = 1+(a : ZMod q)*(v : ZMod q)
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1+(a : ZMod q)*((v : ZMod q)+1) + (a : ZMod q)^2*(v : ZMod q) := by ring
      _ = _ := by rw [hzero, zero_mul, add_zero]

#print axioms quartic_half_split
end Erdos406
