import Erdos406.Definitions
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
The joint scan tests the powers that survive 46 trailing and 24 leading
trits. This reduction keeps the scan and membership of the extremal
witness in that filtered set explicit.
-/

namespace Erdos406

def sharpWitness : ℕ := 26589545242573859173826

/-- The highest occupied trit has zero-based index `Nat.log 3 (2^n)`.
The distance from that trit to the hit must be strictly less than the width. -/
def headHit (n width : ℕ) : Prop :=
  ∃ i ≤ Nat.log 3 (2^n), Nat.log 3 (2^n) < i + width ∧ ternaryDigit (2^n) i = 2

/-- A hit in either window, allowing width zero. -/
def endHit (n width : ℕ) : Prop :=
  headHit n width ∨ ∃ i < width, ternaryDigit (2^n) i = 2

private theorem headHit_mono {n a b : ℕ} (hab : a ≤ b) (h : headHit n a) :
    headHit n b := by
  obtain ⟨i, hi, near, hit⟩ := h
  exact ⟨i, hi, near.trans_le (Nat.add_le_add_left hab i), hit⟩

/-- Only the survivors need the expensive two-ended check. The biconditional
proves that width 55 fails at exactly the specified exponent. -/
theorem sharp_from_scan
    (scan : ∀ r u : ℕ, r < 3^22 → u < 3^15 →
      let n := 3^47 + 1 + 2*(r + 3^22*u)
      ¬ hasTwoThrough n 45 → ¬ headHit n 24 →
        (endHit n 56 ∧ (¬ endHit n 55 ↔ n = sharpWitness)))
    (hw : ¬ hasTwoThrough sharpWitness 45 ∧ ¬ headHit sharpWitness 24)
    (n : ℕ) (lo : 3^47 < n) (hi : n ≤ 3^47 + 2*3^37) :
    endHit n 56 ∧ (¬ endHit n 55 ↔ n = sharpWitness) := by
  by_cases low : hasTwoThrough n 45
  · have ne : n ≠ sharpWitness := fun eq => hw.1 (eq ▸ low)
    obtain ⟨i, h, hit⟩ := low
    have small : endHit n 55 := Or.inr ⟨i, by omega, hit⟩
    exact ⟨Or.inr ⟨i, by omega, hit⟩, iff_of_false (fun h => h small) ne⟩
  by_cases high : headHit n 24
  · have ne : n ≠ sharpWitness := fun eq => hw.2 (eq ▸ high)
    have small : endHit n 55 := Or.inl (headHit_mono (by decide) high)
    exact ⟨Or.inl (headHit_mono (by decide) high), iff_of_false (fun h => h small) ne⟩
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨s, hs⟩ := he
    let v := (n - (3^47 + 1)) / 2
    have hn : n = 3^47 + 1 + 2*v := by
      dsimp [v]
      norm_num at lo ⊢
      omega
    have hv : v < 3^37 := by
      norm_num at hn hi ⊢
      omega
    have hu : v / 3^22 < 3^15 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (3:ℕ)^22)).2
      exact hv.trans_eq (by decide)
    have result := scan (v % 3^22) (v / 3^22) (Nat.mod_lt _ (by positivity)) hu
    rw [Nat.mod_add_div, ← hn] at result
    exact result low high
  · obtain ⟨s, hs⟩ := ho
    exfalso
    apply low
    refine ⟨0, by decide, ?_⟩
    have h4 : Nat.ModEq 3 (4^s) 1 := by
      simpa using (show Nat.ModEq 3 4 1 by decide).pow s
    simpa [ternaryDigit, hs, pow_add, pow_mul, Nat.ModEq, show (2:ℕ)^2 = 4 by decide] using
      h4.mul_right (2:ℕ)

#print axioms sharp_from_scan

end Erdos406
