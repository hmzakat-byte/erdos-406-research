import Erdos406.TwoEndsSharp

namespace Erdos406.Leading

/-- If the first `2` in the leading ternary digits occurs at the end of
the prefix of length `width + 1`, this length is the first successful window. -/
theorem prefix_to_hit {n s p width : ℕ} (pref : 2^n / 3^s = p)
    (large : 3^width ≤ p) (small : p < 3^(width+1)) (last : p % 3 = 2)
    (others : ∀ i < width, p / 3^(i+1) % 3 ≠ 2) :
    headHit n (width+1) ∧ ¬ headHit n width := by
  have high : Nat.log 3 (2^n) = width + s := by
    rw [← pref] at large small
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]
      exact (Nat.le_div_iff_mul_le (by positivity : 0 < (3:ℕ)^s)).mp large
    · rw [Nat.add_right_comm width s 1, pow_add _ (width + 1) s]
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < (3:ℕ)^s)).mp small
  constructor
  · refine ⟨s, by omega, by omega, ?_⟩
    rwa [ternaryDigit, pref]
  · rintro ⟨j, hj, near, hit⟩
    apply others (j - s - 1) (by omega)
    rw [← pref, Nat.div_div_eq_div_mul, ← pow_add,
      show s + (j - s - 1 + 1) = j by omega]
    exact hit

#print axioms prefix_to_hit

end Erdos406.Leading
