import Erdos406.TwoEndsSharp
import Erdos406.ExactCarries

namespace Erdos406.Carry

/-- Binary carries of the canonical split after the lowest `h` ternary digits. -/
def cutPath (h x : ℕ) : ℕ → ℕ := path (3^h) (x % 3^h) (x / 3^h)

/-- The path fixes every ternary digit on or above the cut. -/
theorem digit_above_cut {h x y i : ℕ} (hh : 1 ≤ h) (hi : h ≤ i)
    (same : ∀ k, cutPath h x k = cutPath h y k) :
    ternaryDigit x i = ternaryDigit y i := by
  have hm : 3 ≤ (3:ℕ)^h := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hh
  have eq : x / 3^h = y / 3^h := upper_unique hm same
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [ternaryDigit, ternaryDigit, pow_add, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul y, eq]

/-- A leading two above the cut occurs at one fixed position for every
integer sharing the entire path, including the original power. -/
theorem head_hit_preserved {n w h : ℕ} (hit : headHit n w) (hh : 1 ≤ h)
    (room : h + w ≤ Nat.log 3 (2^n) + 1) :
    ∃ i ≥ h, ternaryDigit (2^n) i = 2 ∧
      ∀ y : ℕ, (∀ k, cutPath h (2^n) k = cutPath h y k) → ternaryDigit y i = 2 := by
  obtain ⟨i, _, near, two⟩ := hit
  have hi : h ≤ i := by omega
  refine ⟨i, hi, two, fun y same => ?_⟩
  exact (digit_above_cut hh hi same).symm.trans two

/-- For exponents from 400 onward, the top 79 trits are above the midpoint cut. -/
theorem midpoint_hit_preserved {n : ℕ} (hn : 400 ≤ n) (hit : headHit n 79) :
    let h := Nat.log 3 (2^n) / 2
    ∃ i ≥ h, ternaryDigit (2^n) i = 2 ∧
      ∀ y : ℕ, (∀ k, cutPath h (2^n) k = cutPath h y k) → ternaryDigit y i = 2 := by
  have len : 160 ≤ Nat.log 3 (2^n) := by
    apply Nat.le_log_of_pow_le (by decide)
    exact (by decide : (3:ℕ)^160 ≤ 2^256).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact head_hit_preserved hit (h := Nat.log 3 (2^n) / 2) (by omega) (by omega)

#print axioms digit_above_cut
#print axioms head_hit_preserved
#print axioms midpoint_hit_preserved

end Erdos406.Carry
