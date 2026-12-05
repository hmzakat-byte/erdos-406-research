import Erdos406.Definitions
import Erdos406.Paper1Lookup
import Mathlib.Tactic

namespace Erdos406

private theorem four_lift_congr (k s d : ℕ) :
    Nat.ModEq (3^(k+2)) (4^(s+d*3^k)) (4^s + 3^(k+1)*d) := by
  let q : ℕ := 3^(k+1)
  have he : 3^(k+2) = q*3 := by rfl
  have hq : q = 3^k*3 := rfl
  have hh : Nat.ModEq (q*3) (4^(3^k)) (1+q) := by
    obtain ⟨z, hz⟩ := Band.lift k
    change (4:ℕ)^(3^k) = 1+q*(1+3*z) at hz
    rw [hz, show 1+q*(1+3*z) = 1+q+(q*3)*z by ring]
    simp [Nat.ModEq]
  have hpow : ∀ t : ℕ, Nat.ModEq (q*3) ((1+q)^t) (1+q*t) := by
    intro t
    induction t with
    | zero => simp [Nat.ModEq]
    | succ t ht =>
      rw [pow_succ]
      apply (ht.mul_right (1+q)).trans
      have hp : (1+q*t)*(1+q) = 1+q*(t+1) + (q*3)*(3^k*t) := by
        conv_lhs => rw [hq]
        conv_rhs => rw [hq]
        ring
      rw [hp]
      simp [Nat.ModEq]
  have hlow : Nat.ModEq 3 (4^s) 1 := by
    simpa using (show Nat.ModEq 3 4 1 by decide).pow s
  rw [he, pow_add, mul_comm d, pow_mul]
  have hh' := ((hh.pow d).trans (hpow d)).mul_left (4^s)
  apply hh'.trans
  have hg := (hlow.mul_left' (q*d))
  rw [mul_one, mul_assoc] at hg
  have hgd : (q*3) ∣ q*(d*3) := by
    refine ⟨d, ?_⟩
    ring
  have hh'' := (hg.of_dvd hgd).add_left (4^s)
  simpa only [mul_add, mul_one, mul_comm (4^s) (q*d)] using hh''

private theorem digit_congr {i x y : ℕ}
    (h : Nat.ModEq (3^(i+1)) x y) : ternaryDigit x i = ternaryDigit y i := by
  unfold Nat.ModEq at h
  unfold ternaryDigit
  rw [← Nat.mod_mul_right_div_self x (3^i) 3, ← Nat.mod_mul_right_div_self y (3^i) 3]
  rw [← pow_succ (3:ℕ) i, h]

theorem quartic_digit_lift (k s d : ℕ) :
    ternaryDigit (4^(s+d*3^k)) (k+1) =
      (ternaryDigit (4^s) (k+1)+d)%3 := by
  rw [digit_congr (four_lift_congr k s d)]
  unfold ternaryDigit
  rw [Nat.add_mul_div_left _ _ (by positivity)]
  omega

private theorem earlier_digit_lift (k s d i : ℕ) (hi : i ≤ k) :
    ternaryDigit (4^(s+d*3^k)) i = ternaryDigit (4^s) i := by
  apply digit_congr
  have hd : (3:ℕ)^(i+1) ∣ 3^(k+2) := pow_dvd_pow _ (by omega)
  apply ((four_lift_congr k s d).of_dvd hd).trans
  have he : (3:ℕ)^(i+1) ∣ 3^(k+1)*d := (pow_dvd_pow _ (by omega)).mul_right _
  simpa using he.modEq_zero_nat.add_left (4^s)

open Classical in
theorem quartic_clean_lifts (k s : ℕ) :
    ((Finset.range 3).filter
      (fun d => bad (k+1) (2*(s+d*3^k)))).card =
      if bad k (2*s) then 2 else 0 := by
  let r := ternaryDigit (4^s) (k+1)
  have r_lt : r < 3 := Nat.mod_lt _ (by decide)
  have step (d : ℕ) :
      bad (k+1) (2*(s+d*3^k)) ↔ bad k (2*s) ∧ (r+d)%3 ≠ 2 := by
    change (∀ i < (k+1)+1, ternaryDigit (2^(2*(s+d*3^k))) i ≠ 2) ↔
      (∀ i < k+1, ternaryDigit (2^(2*s)) i ≠ 2) ∧ (r+d)%3 ≠ 2
    rw [pow_mul, pow_mul]
    change (∀ i < (k+1)+1, ternaryDigit (4^(s+d*3^k)) i ≠ 2) ↔
      (∀ i < k+1, ternaryDigit (4^s) i ≠ 2) ∧ (r+d)%3 ≠ 2
    constructor
    · intro hd
      constructor
      · intro i hi
        rw [← earlier_digit_lift k s d i (by omega)]
        exact hd i (by omega)
      · rw [← quartic_digit_lift k s d]
        exact hd (k+1) (by omega)
    · rintro ⟨hlo, htop⟩ i hi
      by_cases hil : i ≤ k
      · rw [earlier_digit_lift k s d i hil]
        exact hlo i (by omega)
      · have hie : i = k+1 := by omega
        rwa [hie, quartic_digit_lift]
  by_cases h : bad k (2*s)
  · simp only [if_pos h]
    have eq : ((Finset.range 3).filter (fun d => bad (k+1) (2*(s+d*3^k)))) =
        ((Finset.range 3).filter (fun d => (r+d)%3 ≠ 2)) := by
      ext d
      simp only [Finset.mem_filter, step, h, true_and]
    rw [eq]
    interval_cases r <;> decide
  · simp only [if_neg h]
    simp [step, h]

#print axioms quartic_digit_lift
#print axioms quartic_clean_lifts
end Erdos406
