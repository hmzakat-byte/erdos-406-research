import Std

/-!
Binary carries arising when splitting an integer at a ternary digit boundary.
The lemmas allow an arbitrary natural multiplier, with its lower bound
specified where needed. All bit positions are numbered from zero.
-/

namespace Erdos406.Carry

/-- Carry into bit `k` in the sum `A + M * B`. -/
def path (M A B k : Nat) : Nat :=
  (A % 2^k + M * (B % 2^k)) / 2^k

/-- The bit at position `k`, as a natural number. -/
def bit (x k : Nat) : Nat := x / 2^k % 2

private theorem split_bit (x k : Nat) :
    x / 2^k = bit x k + 2 * (x / 2^(k+1)) := by
  unfold bit
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]

private theorem split_sum (M A B q : Nat) :
    A + M * B = (A % q + M * (B % q)) + q * (A / q + M * (B / q)) := by
  calc
    _ = (A % q + q * (A / q)) + M * (B % q + q * (B / q)) := by
      rw [Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by
      rw [Nat.mul_add M, Nat.mul_add q, Nat.mul_left_comm M q]
      omega

/-- The output quotient is the sum of the two high contributions and the carry. -/
theorem quotient (M A B k : Nat) :
    (A + M * B) / 2^k = path M A B k + A / 2^k + M * (B / 2^k) := by
  unfold path
  rw [split_sum M A B (2^k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.add_assoc]

/-- Every transition accounts for the two input bits and the output bit. -/
theorem transition (M A B k : Nat) :
    2 * path M A B (k+1) + bit (A + M * B) k =
      path M A B k + bit A k + M * bit B k := by
  have h := split_bit (A + M * B) k
  rw [quotient, quotient, split_bit A k, split_bit B k,
    Nat.mul_add M, Nat.mul_left_comm M 2] at h
  omega

private theorem bit_lt (x k : Nat) : bit x k < 2 := Nat.mod_lt _ (by decide)

private theorem test_bit (x k : Nat) : x.testBit k = true ↔ bit x k = 1 := by
  simp [bit, Nat.testBit_to_div_mod]

/-- When `M ≥ 3`, the full path determines the higher operand. -/
theorem upper_unique {M A B A' B' : Nat} (hM : 3 ≤ M)
    (h : ∀ k, path M A B k = path M A' B' k) : B = B' := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h₁ := transition M A B k
  have h₂ := transition M A' B' k
  rw [h, h] at h₁
  have ha := bit_lt A k
  have ha' := bit_lt A' k
  have hy := bit_lt (A + M * B) k
  have hy' := bit_lt (A' + M * B') k
  have hb : bit B k = 0 ∨ bit B k = 1 := by have := bit_lt B k; omega
  have hb' : bit B' k = 0 ∨ bit B' k = 1 := by have := bit_lt B' k; omega
  have e : bit B k = bit B' k := by
    rcases hb with hb | hb <;> rcases hb' with hb' | hb' <;>
      simp only [hb, hb', Nat.mul_zero, Nat.mul_one] at h₁ h₂ <;> omega
  rw [Nat.testBit_to_div_mod, Nat.testBit_to_div_mod]
  unfold bit at e
  rw [e]

private theorem disjoint_iff {a e : Nat} :
    a &&& e = 0 ↔ ∀ k, (a + e) / 2^k = a / 2^k + e / 2^k := by
  constructor
  · intro hd k
    induction k with
    | zero => simp
    | succ k ih =>
      have hbits : bit a k + bit e k < 2 := by
        have h := congrArg (fun x : Nat => x.testBit k) hd
        change (a &&& e).testBit k = (0:Nat).testBit k at h
        rw [Nat.testBit_and, Nat.zero_testBit, Bool.eq_false_iff, ne_eq, Bool.and_eq_true, test_bit, test_bit] at h
        have := bit_lt a k
        have := bit_lt e k
        omega
      rw [split_bit (a + e) k, split_bit a k, split_bit e k] at ih
      have := bit_lt (a + e) k
      omega
  · intro hd
    apply Nat.eq_of_testBit_eq
    intro k
    have h := hd k
    rw [split_bit (a + e) k, split_bit a k, split_bit e k, hd (k+1)] at h
    have := bit_lt (a + e) k
    have low : ¬(bit a k = 1 ∧ bit e k = 1) := by omega
    rw [Nat.testBit_and, Nat.zero_testBit]
    rwa [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, test_bit, test_bit]

private theorem power_disjoint {n e : Nat} (he : e < 2^n) : 2^n &&& e = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : n = k
  · subst k
    simp [Nat.testBit_lt_two_pow he]
  · simp [Nat.testBit_two_pow_of_ne hk]

/-- At every position below or at the power's top bit the lower sum
is exactly the carry times the radix of that position. -/
theorem exact_low_sum {M A B n k : Nat} (hx : A + M * B = 2^n) (hk : k ≤ n) :
    A % 2^k + M * (B % 2^k) = 2^k * path M A B k := by
  have hd : 2^k ∣ A + M * B := hx.symm ▸ Nat.pow_dvd_pow 2 hk
  have h := Nat.mul_div_cancel' hd
  rw [quotient, Nat.mul_add, Nat.mul_add] at h
  have hs := split_sum M A B (2^k)
  rw [Nat.mul_add (2^k)] at hs
  omega

/-- All binary carries coincide exactly when the upper operand stays
fixed and the lower one is increased by switching zero bits to ones.
The bounds on the lower operands keep both decompositions canonical. -/
theorem same_path_iff {M n A B A' B' : Nat}
    (hM : 3 ≤ M) (hMn : M < 2^n) (ha : A < M) (ha' : A' < M)
    (hx : A + M * B = 2^n) :
    (∀ k, path M A B k = path M A' B' k) ↔
      B' = B ∧ ∃ e : Nat, A' = A + e ∧ A &&& e = 0 := by
  constructor
  · intro h
    have hu := upper_unique hM h
    subst B'
    have hle : A ≤ A' := by
      have h₁ := quotient M A B n
      have h₂ := quotient M A' B n
      rw [hx, Nat.div_self (Nat.two_pow_pos n),
        Nat.div_eq_of_lt (Nat.lt_trans ha hMn), h n] at h₁
      rw [Nat.div_eq_of_lt (Nat.lt_trans ha' hMn)] at h₂
      apply Nat.le_of_not_lt
      intro hn
      rw [Nat.div_eq_of_lt (show A' + M * B < 2^n by omega)] at h₂
      omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨rfl, e, he, disjoint_iff.mpr ?_⟩
    have hl := disjoint_iff.mp (power_disjoint (show e < 2^n by omega))
    intro k
    have heq : A' + M * B = 2^n + e := by omega
    have h₁ := quotient M A B k
    have h₂ := quotient M A' B k
    rw [hx, h k] at h₁
    rw [heq, hl k, he] at h₂
    rw [he] at h₁
    omega
  · rintro ⟨rfl, e, he, hd⟩ k
    have heq : A' + M * B' = 2^n + e := by omega
    have hl := disjoint_iff.mp (power_disjoint (show e < 2^n by omega))
    have h₁ := quotient M A B' k
    have h₂ := quotient M A' B' k
    rw [hx] at h₁
    rw [heq, hl k] at h₂
    have hp := disjoint_iff.mp hd k
    rw [← he] at hp
    omega

/-- Nyx's example with multiplier 3^10. The two integers are 2^18
and 264736, so the common path does not determine the output. -/
theorem collision (k : Nat) :
    path (3^10) 25948 4 k = path (3^10) 28540 4 k :=
  (same_path_iff (n := 18) (M := 3^10) (A := 25948) (A' := 28540) (B := 4) (B' := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
      ⟨rfl, 2592, by decide, by decide⟩ k

/-- The two outputs differ in ternary cleanliness despite the common path.
They also agree modulo 32 but differ modulo 64. -/
theorem collision_digits :
    25948 + 3^10 * 4 = 2^18 ∧ 28540 + 3^10 * 4 = 264736 ∧
    2^18 / 3^4 % 3 = 2 ∧
    2^18 % 32 = 264736 % 32 ∧ 2^18 % 64 ≠ 264736 % 64 ∧
    ∀ i : Nat, 264736 / 3^i % 3 ≠ 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro i
  by_cases hi : i < 12
  · have h : ∀ j : Fin 12, 264736 / 3^j.val % 3 ≠ 2 := by decide
    exact h ⟨i, hi⟩
  · have h : 264736 < 3^i := Nat.lt_of_lt_of_le (by decide : 264736 < 3^12)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))
    rw [Nat.div_eq_of_lt h]
    decide

#print axioms quotient
#print axioms transition
#print axioms exact_low_sum
#print axioms upper_unique
#print axioms same_path_iff
#print axioms collision
#print axioms collision_digits

end Erdos406.Carry
