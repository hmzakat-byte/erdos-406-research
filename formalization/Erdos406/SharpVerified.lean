import Erdos406.LeadingWitnesses
import Erdos406.SharpTail

/-! The two-ended witness and a reduction that only requires scan data
for the other surviving exponents. -/

namespace Erdos406

/-- The witness needs exactly 56 digits when reading from both ends. -/
theorem sharp_witness_exact :
    endHit sharpWitness 56 ∧ ¬ endHit sharpWitness 55 := by
  refine ⟨Or.inl Leading.first_56.1, ?_⟩
  rintro (hh | ⟨i, hi, hit⟩)
  · exact Leading.first_56.2 hh
  · exact sharp_tail ⟨i, Nat.le_of_lt hi, hit⟩

/-- The scan premise may omit the witness entirely. Every remaining
survivor needs only a hit in the smaller window. -/
theorem sharp_from_other_survivors
    (scan : ∀ r u : ℕ, r < 3^22 → u < 3^15 →
      let n := 3^47 + 1 + 2*(r + 3^22*u)
      ¬ hasTwoThrough n 45 → ¬ headHit n 24 → n ≠ sharpWitness → endHit n 55)
    (n : ℕ) (lo : 3^47 < n) (hi : n ≤ 3^47 + 2*3^37) :
    endHit n 56 ∧ (¬ endHit n 55 ↔ n = sharpWitness) := by
  refine sharp_from_scan ?_ ?_ n lo hi
  · intro r u hr hu
    let m := 3^47 + 1 + 2*(r + 3^22*u)
    change ¬ hasTwoThrough m 45 → ¬ headHit m 24 →
      endHit m 56 ∧ (¬ endHit m 55 ↔ m = sharpWitness)
    intro low high
    by_cases h : m = sharpWitness
    · rw [h]
      exact ⟨sharp_witness_exact.1, iff_of_true sharp_witness_exact.2 rfl⟩
    have hh : endHit m 55 := scan r u hr hu low high h
    refine ⟨?_, iff_of_false (fun bad => bad hh) h⟩
    rcases hh with ⟨i, hi, near, hit⟩ | ⟨i, hi, hit⟩
    · exact Or.inl ⟨i, hi, Nat.lt_succ_of_lt near, hit⟩
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hit⟩
  · constructor
    · rintro ⟨i, hi, hit⟩
      exact sharp_tail ⟨i, hi.trans (by decide), hit⟩
    · rintro ⟨i, hi, near, hit⟩
      exact Leading.first_56.2 ⟨i, hi, near.trans_le (Nat.add_le_add_left (by decide) i), hit⟩

#print axioms sharp_witness_exact
#print axioms sharp_from_other_survivors

end Erdos406
