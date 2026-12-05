import Erdos406.Paper3Periodicity
import Mathlib.Data.Nat.ModEq

namespace Erdos406

private theorem interval_oddUnits (n : ℕ) (h : Odd n) :
    hasTwoThrough n 0 := by
  obtain ⟨s, hs⟩ := h
  refine ⟨0, le_rfl, ?_⟩
  have h4 : Nat.ModEq 3 (4^s) 1 := by
    simpa using (show Nat.ModEq 3 4 1 by decide).pow s
  simpa [ternaryDigit, hs, pow_add, pow_mul, Nat.ModEq, show (2:ℕ)^2 = 4 by decide] using
    h4.mul_right (2:ℕ)

private theorem widenHit {n a b : ℕ}
    (hab : a ≤ b) (ha : hasTwoThrough n a) : hasTwoThrough n b := by
  obtain ⟨i, hi, hd⟩ := ha
  exact ⟨i, hi.trans hab, hd⟩

theorem paper3_intervals
    (offsetCheck : ∀ h : ℤ, |h| < (3 : ℤ)^27 → ¬fiveOffsets h → signedHit h 76)
    (bridgeCheck : ∀ (n j c : ℕ) (h : ℤ),
      46 ≤ j → j < 76 → (c = 1 ∨ c = 2) → |h| < (3 : ℤ)^27 → Even n →
      (n : ℤ) = (c : ℤ)*3^j+h → ¬signedHit h j → hasTwoThrough n (j+36))
    (fiveCheck : ∀ (n j c : ℕ) (h : ℤ),
      76 ≤ j → (c = 1 ∨ c = 2) → fiveOffsets h → Even n →
      (n : ℤ) = (c : ℤ)*3^j+h → hasTwoThrough n (j+5))
    (n j c : ℕ) (h : ℤ) (hj : 46 ≤ j) (hc : c = 1 ∨ c = 2)
    (hh : |h| < (3 : ℤ)^27) (hn : (n : ℤ) = (c : ℤ)*3^j+h) :
    hasTwoThrough n (if j < 76 then j+36 else j+5) := by
  by_cases he : Even n
  · by_cases hjlt : j < 76
    · rw [if_pos hjlt]
      by_cases hhj : signedHit h j
      · exact widenHit (by omega) (interval_inherit n j c j h he hn le_rfl hhj)
      · exact bridgeCheck n j c h hj hjlt hc hh he hn hhj
    · rw [if_neg hjlt]
      have hjge : 76 ≤ j := by omega
      by_cases hfive : fiveOffsets h
      · exact fiveCheck n j c h hjge hc hfive he hn
      · exact widenHit (by omega)
          (interval_inherit n j c 76 h he hn hjge (offsetCheck h hh hfive))
  · exact widenHit (Nat.zero_le _) (interval_oddUnits n (Nat.not_even_iff_odd.mp he))

#print axioms paper3_intervals

end Erdos406
