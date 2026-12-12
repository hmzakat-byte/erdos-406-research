import Erdos406.TwoEndsSharp

namespace Erdos406

/- Binary exponentiation with the least significant bit first. Reducing
after each squaring keeps the certificate small enough for the kernel. -/

private def bitValue : List ℕ → ℕ
  | [] => 0
  | b :: bs => bitValue bs * 2 + b

private def binaryResidue (m : ℕ) : List ℕ → ℕ
  | [] => 1 % m
  | b :: bs => ((binaryResidue m bs)^2 * 2^b) % m

private theorem binaryResidue_eq (m : ℕ) (bs : List ℕ) :
    binaryResidue m bs = 2^(bitValue bs) % m := by
  induction bs with
  | nil => simp [binaryResidue, bitValue]
  | cons b bs ih =>
    rw [binaryResidue, bitValue, ih, pow_add, pow_mul]
    have h : Nat.ModEq m (2^(bitValue bs) % m) (2^(bitValue bs)) := Nat.mod_mod _ _
    exact (h.pow 2).mul_right (2^b)

private def sharpBits : List ℕ :=
  [0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0,
   1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1,
   0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1,
   0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1,
   0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1]

set_option maxRecDepth 4096 in
private theorem sharp_residue :
    2^sharpWitness % 3^57 = 1279534514828212701547759579 := by
  have hb : bitValue sharpBits = sharpWitness := by decide
  rw [← hb, ← binaryResidue_eq]
  decide

private theorem digit_mod {i k : ℕ} (x : ℕ) (h : i < k) :
    ternaryDigit x i = ternaryDigit (x % 3^k) i := by
  unfold ternaryDigit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 3^k),
    ← pow_succ, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 h)]

/-- The 56 lowest ternary digits of the witness contain no two. -/
theorem sharp_tail : ¬ hasTwoThrough sharpWitness 55 := by
  rintro ⟨i, hi, hit⟩
  have good : ∀ j : Fin 56, ternaryDigit 1279534514828212701547759579 j.val ≠ 2 := by
    decide
  rw [digit_mod _ (show i < 57 by omega), sharp_residue] at hit
  exact good ⟨i, by omega⟩ hit

/-- The 57th ternary digit, counting from the right, is a two. -/
theorem sharp_tail_hit : ternaryDigit (2^sharpWitness) 56 = 2 := by
  rw [digit_mod _ (show 56 < 57 by decide), sharp_residue]
  decide

#print axioms sharp_tail
#print axioms sharp_tail_hit

end Erdos406
