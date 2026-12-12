import Erdos406.LeadingRotation
import Erdos406.TwoEndsSharp

/-!
Interface between the rotation proof and the leading-digit scan.
Rows index the clean 16-trit words beginning with 1. Columns index
all padded clean 14-trit words. The logarithm estimates for these
tables and the finite tests of the visits are explicit premises.
-/

namespace Erdos406.Leading

abbrev Row := Fin (2^15)
abbrev Col := Fin (2^14)

/-- Conclusion checked by the filters and the separate high-precision audit. -/
def passes (n : ℕ) : Prop := headHit n 79 ∧ (n % 2 = 0 → headHit n 76)

/-- Reduction for the part of the interval covered by the modular loop.
The powers below 400 are checked separately by direct exponentiation. -/
theorem leading_from_scan (I V : Row → ℕ) (z : Col → ℕ)
    (window : ∀ n : ℕ, 400 ≤ n → n < Q → ¬ headHit n 30 →
      ∃ (r : Row) (c : Col) (d : ℕ),
        let J := I r + V r * z c / D
        S*Q*d + S*J < Q*(a+1)*n + S ∧
        20*(Q*a*n) < 20*(S*Q*d + S*J) + 67*S)
    (scan : ∀ (r : Row) (c : Col) (t : ℕ), t < 4 →
      let m := fourVisit (I r + V r * z c / D) t
      400 ≤ m → passes m)
    (n : ℕ) (lo : 400 ≤ n) (hi : n < Q) : passes n := by
  by_cases hh : headHit n 30
  · obtain ⟨i, hi, near, hit⟩ := hh
    exact ⟨⟨i, hi, near.trans_le (Nat.add_le_add_left (by decide) i), hit⟩,
      fun _ => ⟨i, hi, near.trans_le (Nat.add_le_add_left (by decide) i), hit⟩⟩
  obtain ⟨r, c, d, hl, hu⟩ := window n lo hi hh
  obtain ⟨t, ht, he⟩ := four_coverage n d (I r) (V r) (z c) hi hl hu
  have candidate : 400 ≤ fourVisit (I r + V r * z c / D) t →
      passes (fourVisit (I r + V r * z c / D) t) := scan r c t ht
  rw [he] at candidate
  exact candidate lo

#print axioms leading_from_scan

end Erdos406.Leading
