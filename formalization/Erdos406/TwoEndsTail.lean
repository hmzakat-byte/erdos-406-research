import Erdos406.Paper4Lifts

namespace Erdos406

private theorem tail_period (h s j : ℕ) :
    4^(s + j*3^h) % 3^(h+1) = 4^s % 3^(h+1) := by
  have hunit : Nat.ModEq (3^(h+1)) (4^(3^h)) 1 := by
    obtain ⟨k, hk⟩ := Band.lift h
    rw [hk]
    simp [Nat.ModEq]
  rw [pow_add, mul_comm j, pow_mul]
  have e := (hunit.pow j).mul_left (4^s)
  rw [one_pow, mul_one] at e
  exact e

/-- Any admissible low word occurs in each complete period of exponents.
The proof appends its next trit using the lift from Paper 4. -/
theorem tail_progression (h start B : ℕ) (hb : B < 3^(h+1)) (hu : B % 3 = 1) :
    ∃ s₀ : ℕ, start ≤ s₀ ∧ s₀ < start + 3^h ∧
      ∀ j : ℕ, 4^(s₀ + j*3^h) % 3^(h+1) = B := by
  induction h generalizing B with
  | zero =>
      refine ⟨start, le_rfl, by simp, fun j => ?_⟩
      rw [tail_period, pow_one]
      have e : Nat.ModEq 3 (4^start) 1 := by
        simpa using (show Nat.ModEq 3 4 1 by decide).pow start
      change 4^start % 3 = 1 % 3 at e
      rw [e]
      change B < 3 at hb
      omega
  | succ h ih =>
      have hunit : B % 3^(h+1) % 3 = 1 := by
        rw [pow_succ, Nat.mod_mul_left_mod, hu]
      obtain ⟨s, hs, hs', step⟩ :=
        ih (B % 3^(h+1)) (Nat.mod_lt _ (by positivity)) hunit
      let r := ternaryDigit (4^s) (h+1)
      let t := ternaryDigit B (h+1)
      have hr : r < 3 := Nat.mod_lt _ (by decide)
      have ht : t < 3 := Nat.mod_lt _ (by decide)
      let d := (t + 3 - r) % 3
      have hd : d ≤ 2 := by unfold d; omega
      have hdigit : (r+d)%3 = t := by unfold d; omega
      refine ⟨s+d*3^h, by omega, ?_, fun j => ?_⟩
      · rw [pow_succ]
        have := Nat.mul_le_mul_right (3^h) hd
        omega
      · rw [tail_period]
        have high := quartic_digit_lift h s d
        change ternaryDigit (4^(s+d*3^h)) (h+1) = (r+d)%3 at high
        rw [hdigit] at high
        change 4^(s+d*3^h) / 3^(h+1) % 3 = B / 3^(h+1) % 3 at high
        have split : 4^(s+d*3^h) % 3^(h+1+1) = B % 3^(h+1+1) := by
          rw [pow_succ 3 (h+1), Nat.mod_mul, Nat.mod_mul (x := B), step d, high]
        exact split.trans (Nat.mod_eq_of_lt hb)

#print axioms tail_progression

end Erdos406
