import Erdos406.Paper3Coverage
import Erdos406.Paper3FiveOffsets

namespace Erdos406

/-- Compose the contiguous-range proof with the checked fixed-center reduction. -/
theorem paper3_coverage_from_checks
    (prior : ∀ n : ℕ, n ≤ 4*3^45 → (clean n ↔ exception n))
    (scanI : ∀ n : ℕ, Even n → 4*3^45 ≤ n →
      n < 2*3^46 → hasTwoThrough n 125)
    (scanII : ∀ n : ℕ, Even n → 2*3^46 ≤ n →
      n < 3^47 → hasTwoThrough n 122)
    (offsetCheck : ∀ h : ℤ, |h| < (3 : ℤ)^27 →
      ¬ fiveOffsets h → signedHit h 76)
    (bridgeCheck : ∀ (n j c : ℕ) (h : ℤ),
      46 ≤ j → j < 76 → (c = 1 ∨ c = 2) → |h| < (3 : ℤ)^27 →
      Even n → (n : ℤ) = (c : ℤ)*3^j+h →
      ¬ signedHit h j → hasTwoThrough n (j+36))
    (n : ℕ) (hn : n ≤ 3^47+3^27-1) :
    clean n ↔ exception n := by
  refine paper3_coverage prior scanI scanII ?_ n hn
  intro t ht
  have H := paper3_intervals offsetCheck bridgeCheck five_offset_hits
    t 47 1 ((t : ℤ)-3^47) (by decide) (Or.inl rfl) ht (by ring)
  rw [if_pos (by decide : (47 : ℕ) < 76), show (47 : ℕ)+36 = 83 by decide] at H
  exact H

#print axioms paper3_coverage_from_checks
end Erdos406
