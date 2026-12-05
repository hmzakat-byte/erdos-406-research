import Erdos406.Definitions
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace Erdos406

theorem signed_cube (i : ℕ) :
    ∃ z : ℤ, (-2 : ℤ)^(3^i) = 1 + (3 : ℤ)^(i+1) * (-1 + 3*z) := by
  induction i with
  | zero => exact ⟨0, by norm_num⟩
  | succ i ih =>
      obtain ⟨w, hw⟩ := ih
      let t := -1 + 3*w
      let b : ℤ := 3^i
      refine ⟨w + b*t^2 + b^2*t^3, ?_⟩
      rw [pow_succ (3:ℕ) i, pow_mul, hw]
      simp only [pow_succ]
      dsimp [b, t]
      ring

private theorem signed_pow_reduce (i e : ℕ) :
    Int.ModEq ((3 : ℤ)^(i+1)) ((-2 : ℤ)^e) ((-2 : ℤ)^(e % 3^i)) := by
  obtain ⟨z, hz⟩ := signed_cube i
  have hunit : Int.ModEq ((3 : ℤ)^(i+1)) ((-2 : ℤ)^(3^i)) 1 := by
    rw [Int.modEq_iff_dvd, hz]
    exact ⟨1-3*z, by ring⟩
  have hex : ((-2 : ℤ)^e) = (-2 : ℤ)^(e%3^i) * (((-2 : ℤ)^(3^i))^(e/3^i)) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [hex]
  simpa only [one_pow, mul_one] using (hunit.pow (e/3^i)).mul_left
    ((-2 : ℤ)^(e%3^i))

private theorem signed_pow_congr {i u v : ℕ}
    (h : Int.ModEq ((3 : ℤ)^i) (u : ℤ) (v : ℤ)) :
    Int.ModEq ((3 : ℤ)^(i+1)) ((-2 : ℤ)^u) ((-2 : ℤ)^v) := by
  have h' : u % (3:ℕ)^i = v % (3:ℕ)^i := by exact_mod_cast h.eq
  have hv := signed_pow_reduce i v
  rw [← h'] at hv
  exact (signed_pow_reduce i u).trans hv.symm

private theorem signed_representative (i : ℕ) (a : ℤ) :
    Int.ModEq ((3 : ℤ)^i)
      ((a % (3 : ℤ)^(i+1)).toNat : ℤ) a := by
  have hnonneg : 0 ≤ a % (3 : ℤ)^(i+1) := Int.emod_nonneg _ (by positivity)
  rw [Int.toNat_of_nonneg hnonneg]
  exact (Int.mod_modEq a ((3:ℤ)^(i+1))).of_dvd (pow_dvd_pow _ (by omega))

theorem signed_period (i : ℕ) (m n : ℤ) (h : Int.ModEq (3^i) m n) :
    signedResidue (i+1) m = signedResidue (i+1) n := by
  unfold signedResidue
  exact (signed_pow_congr ((signed_representative i m).trans
    (h.trans (signed_representative i n).symm))).eq

private theorem signed_residue_nat (i n : ℕ) :
    signedResidue (i+1) (n : ℤ) = (-2 : ℤ)^n % (3 : ℤ)^(i+1) := by
  unfold signedResidue
  exact (signed_pow_congr (signed_representative i (n : ℤ))).eq

private theorem digit_of_reduce (x i : ℕ) :
    (x % 3^(i+1) / 3^i)%3 = ternaryDigit x i := by
  let p : ℕ := 3^i
  have hp : 0 < p := by dsimp [p]; positivity
  have hm : 3*(x/(p*3))*p = p*3*(x/(p*3)) := by ring
  have hx : x % (p*3) + (3*(x/(p*3)))*p = x := by
    rw [hm]
    exact Nat.mod_add_div x (p*3)
  have hy : x/p = x%(p*3)/p + 3*(x/(p*3)) := by
    calc
      x/p = (x%(p*3) + (3*(x/(p*3)))*p) / p := congrArg (· / p) hx.symm
      _ = _ := Nat.add_mul_div_right _ _ hp
  change (x%(p*3)/p)%3 = (x/p)%3
  rw [hy, Nat.add_mul_mod_self_left]

theorem interval_inherit (n j c k : ℕ) (h : ℤ) (he : Even n)
    (hn : (n : ℤ) = (c : ℤ)*3^j+h) (hk : k ≤ j)
    (hoff : signedHit h k) : hasTwoThrough n k := by
  obtain ⟨i, hik, hi⟩ := hoff
  refine ⟨i, hik, ?_⟩
  have hij := hik.trans hk
  have hjpow : (3:ℤ)^j = 3^i * 3^(j-i) := by
    have hexp : j = i + (j-i) := by omega
    calc (3:ℤ)^j = 3^(i+(j-i)) := congrArg (fun x : ℕ => (3:ℤ)^x) hexp
      _ = _ := pow_add ..
  have hmod : Int.ModEq ((3:ℤ)^i) (n : ℤ) h := by
    rw [Int.modEq_iff_dvd, hn, hjpow]
    exact ⟨-(c:ℤ)*3^(j-i), by ring⟩
  have hm := signed_period i (n : ℤ) h hmod
  rw [signed_residue_nat, he.neg_pow] at hm
  unfold signedDigit at hi
  rw [← hm] at hi
  have hd : ((2 : ℕ)^n % 3^(i+1) / 3^i)%3 = 2 := by exact_mod_cast hi
  rwa [digit_of_reduce] at hd

#print axioms signed_cube
#print axioms signed_period
#print axioms interval_inherit

end Erdos406
