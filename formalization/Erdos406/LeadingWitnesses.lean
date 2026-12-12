import Erdos406.LeadingBounds
import Erdos406.LeadingPrefix

/-! Exact first hits. These proofs use no enumeration or logarithm assumptions. -/

namespace Erdos406.Leading

private theorem digits {n s p width : ℕ} (pref : topDigits n s p)
    (test : 3^width ≤ p ∧ p < 3^(width+1) ∧ p % 3 = 2 ∧
      ∀ i : Fin width, p / 3^(i.val+1) % 3 ≠ 2) :
    headHit n (width+1) ∧ ¬ headHit n width :=
  prefix_to_hit (n := n) (s := s) (p := p) pref test.1 test.2.1 test.2.2.1 fun i hi => test.2.2.2 ⟨i, hi⟩

set_option maxRecDepth 8192

/-- Among all exponents in the scan, a window of 78 can fail. -/
theorem first_79 :
    headHit 28790143261335 79 ∧ ¬ headHit 28790143261335 78 :=
  digits (width := 78) all_prefix (by decide)

/-- Among even exponents in the scan, a window of 75 can fail. -/
theorem first_76 :
    headHit 27665424814010 76 ∧ ¬ headHit 27665424814010 75 :=
  digits (width := 75) even_prefix (by decide)

/-- The leading end of the earlier two-ended extremal example. -/
theorem first_56 :
    headHit sharpWitness 56 ∧ ¬ headHit sharpWitness 55 :=
  digits (width := 55) paperThree_prefix (by decide)

#print axioms first_79
#print axioms first_76
#print axioms first_56

end Erdos406.Leading
