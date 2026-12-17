import Std

/-! Exact four-trit test. The finite check has 54 exponents, one for each
residue modulo a period of the powers of two modulo 81. -/

namespace Erdos406.ZeroTail

private theorem block (q : Nat) : 2^(54*q) % 81 = 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]

private theorem period (n : Nat) : 2^n % 81 = 2^(n % 54) % 81 := by
  calc
    2^n % 81 = 2^(n % 54 + 54 * (n / 54)) % 81 := by rw [Nat.mod_add_div]
    _ = 2^(n % 54) % 81 := by
      rw [Nat.pow_add, Nat.mul_mod, block, Nat.mul_one, Nat.mod_mod]

private theorem low_digit (x : Nat) (j : Fin 4) :
    x / 3^j.val % 3 = x % 81 / 3^j.val % 3 := by
  have hd : 3^(j.val+1) ∣ 81 := Nat.pow_dvd_pow 3 (show j.val + 1 ≤ 4 from j.isLt)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 81),
      ← Nat.pow_succ, Nat.mod_mod_of_dvd _ hd]

private theorem table : ∀ a : Fin 54,
    (∀ j : Fin 4, 2^a.val % 81 / 3^j.val % 3 ≠ 2) ↔
      a.val % 2 = 0 ∧ a.val % 27 ∈ [0, 18, 2, 20, 8, 26, 15, 24] := by
  decide +kernel

/-- All and only the exponents yielding a clean four-trit suffix. -/
theorem four_clean_iff (n : Nat) :
    (∀ j : Fin 4, 2^n / 3^j.val % 3 ≠ 2) ↔
      n % 2 = 0 ∧ n % 27 ∈ [0, 18, 2, 20, 8, 26, 15, 24] := by
  have h := table ⟨n % 54, Nat.mod_lt n (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (show 2 ∣ 54 by decide),
             Nat.mod_mod_of_dvd n (show 27 ∣ 54 by decide)] at h
  refine Iff.trans ?_ h
  apply forall_congr'
  intro j
  rw [low_digit (2^n) j, period]

#print axioms four_clean_iff

end Erdos406.ZeroTail
