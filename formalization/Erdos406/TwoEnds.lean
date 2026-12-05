import Erdos406.TwoEndsGrid
import Erdos406.TwoEndsHead
import Erdos406.TwoEndsTail

namespace Erdos406

/-- Arbitrarily long prescribed ends occur simultaneously. The head and tail
each have h+1 trits. The length condition keeps them disjoint. -/
theorem prescribe_ends :
    ∀ H : ℕ, ∃ h ≥ H, ∀ start : ℕ, 3^(2*(h+1)-1) ≤ 4^start →
      ∀ A B : ℕ, 3^h ≤ A → A < 3^(h+1) →
        B < 3^(h+1) → B % 3 = 1 →
        ∃ s : ℕ, start ≤ s ∧ s < start + 40*(3^h)^2 ∧
          4^s % 3^(h+1) = B ∧
          ∃ j : ℕ, h+1 ≤ j ∧ 4^s / 3^j = A := by
  intro H
  obtain ⟨h, hh, hg⟩ := JointScales.arbitrarily_good endAlpha endAlpha_irr H
  refine ⟨h, hh, ?_⟩
  intro start hs A B ha hb hc hd
  obtain ⟨s₀, hlow, hhigh, ht⟩ := tail_progression h start B hc hd
  obtain ⟨l, u, hw, hhead⟩ := head_arc h A ha hb
  obtain ⟨j, hj, z, hz, hz'⟩ := good_grid endAlpha ((s₀ : ℝ)*endAlpha) l u h hg hw
  have low : start ≤ s₀ + j*3^h := by omega
  have high : s₀ + j*3^h < start + 40*(3^h)^2 := by
    have t := Nat.mul_le_mul_right (3^h) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul, mul_assoc, ← sq] at t
    omega
  refine ⟨_, low, high, ht j, hhead _ z (hs.trans (Nat.pow_le_pow_right (by decide) low)) ?_ ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_mul] using hz
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_mul] using hz'

#print axioms prescribe_ends

end Erdos406
