import Erdos406.Paper1Lookup
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace Erdos406

private theorem fourOrderUpper (r : ℕ) : (4 : ZMod (3^(r+1)))^(3^r) = 1 := by
  have h : Nat.ModEq (3^(r+1)) (4^(3^r)) 1 := by
    obtain ⟨z,hz⟩ := Band.lift r
    rw [hz]
    simp [Nat.ModEq]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (ZMod.eq_iff_modEq_nat (3^(r+1))).2 h

theorem quartic_order (r : ℕ) : orderOf (4 : ZMod (3^(r+1))) = 3^r := by
  cases r with
  | zero =>
      have h := fourOrderUpper 0
      simp only [pow_zero, pow_one] at h
      rw [h, orderOf_one, pow_zero]
  | succ r =>
      letI : Fact (Nat.Prime 3) := ⟨by decide⟩
      apply orderOf_eq_prime_pow (p:=3) (n:=r) _ (fourOrderUpper (r+1))
      intro he
      have hm : Nat.ModEq (3^(r+2)) (4^(3^r)) 1 := (ZMod.eq_iff_modEq_nat _).1 (by
        simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using he)
      have hpos : 1 ≤ (4:ℕ)^(3^r) := Nat.succ_le_of_lt (by positivity)
      have hd := (Nat.modEq_iff_dvd' hpos).1 hm.symm
      obtain ⟨z,hz⟩ := Band.lift r
      rw [hz, Nat.add_sub_cancel_left, pow_succ (3:ℕ) (r+1)] at hd
      have hz3 : 3 ∣ 1+3*z := (Nat.mul_dvd_mul_iff_left (by positivity)).1 hd
      obtain ⟨i,hi⟩ := hz3
      omega

end Erdos406

#print axioms Erdos406.quartic_order
