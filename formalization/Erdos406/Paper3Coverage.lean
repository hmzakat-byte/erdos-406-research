import Erdos406.Definitions
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace Erdos406

theorem scanII_cutoff (r u : ℕ) (hr : r < 3^27) :
    2*(r+3^27*u) < 3^46 ↔ u < 3^19/2 ∨ (u = 3^19/2 ∧ r ≤ 3^27/2) := by
  norm_num at hr ⊢
  omega

private theorem endI_expansion (i : ℕ) :
    ∃ k : ℕ, (4:ℕ)^(3^(i+1)) = 1 + 3^(i+2)*(7+9*k) := by
  induction i with
  | zero => exact ⟨0, by norm_num⟩
  | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      let q : ℕ := 3^i
      let w : ℕ := 7+9*k
      refine ⟨k+q*w^2+3*q^2*w^3, ?_⟩
      rw [pow_succ (3:ℕ) (i+1), pow_mul, hk]
      simp only [pow_succ]
      dsimp [q, w]
      ring

private theorem endI_digit_general (i : ℕ) :
    ternaryDigit (2^(2*3^(i+1))) (i+3) = 2 := by
  obtain ⟨k, hk⟩ := endI_expansion i
  have he : (2:ℕ)^(2*3^(i+1)) = (1+3^(i+2)) + (2+3*k)*3^(i+3) := by
    calc
      _ = (4:ℕ)^(3^(i+1)) := by rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
      _ = _ := by
        rw [hk, show (3:ℕ)^(i+3) = 3^(i+2)*3 by rw [pow_succ]]
        ring
  have hpos : 0 < (3:ℕ)^(i+2) := by positivity
  have hlt : 1 + (3:ℕ)^(i+2) < 3^(i+3) := by
    rw [show (3:ℕ)^(i+3) = 3^(i+2)*3 by rw [pow_succ]]
    omega
  unfold ternaryDigit
  rw [he, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt]
  omega

private theorem endI_digit : ternaryDigit (2^(2*3^46)) 48 = 2 := by
  have h := endI_digit_general 45
  rw [show (45:ℕ)+1 = 46 by decide, show (45:ℕ)+3 = 48 by decide] at h
  exact h

private theorem coverage_oddUnits (n : ℕ) (h : Odd n) :
    hasTwoThrough n 0 := by
  obtain ⟨s, hs⟩ := h
  refine ⟨0, le_rfl, ?_⟩
  have h4 : Nat.ModEq 3 (4^s) 1 := by
    simpa using (show Nat.ModEq 3 4 1 by decide).pow s
  simpa [ternaryDigit, hs, pow_add, pow_mul, Nat.ModEq, show (2:ℕ)^2 = 4 by decide] using
    h4.mul_right (2:ℕ)

private theorem hit_not_clean {n k : ℕ}
    (h : hasTwoThrough n k) : ¬ clean n := by
  obtain ⟨i, _, hi⟩ := h
  exact fun hc => hc i hi

theorem paper3_coverage
    (prior : ∀ n : ℕ, n ≤ 4*3^45 → (clean n ↔ exception n))
    (scanI : ∀ n : ℕ, Even n → 4*3^45 ≤ n → n < 2*3^46 → hasTwoThrough n 125)
    (scanII : ∀ n : ℕ, Even n → 2*3^46 ≤ n → n < 3^47 → hasTwoThrough n 122)
    (endInterval : ∀ n : ℕ, |(n : ℤ) - 3^47| < (3 : ℤ)^27 → hasTwoThrough n 83)
    (n : ℕ) (hn : n ≤ 3^47+3^27-1) : clean n ↔ exception n := by
  by_cases hsmall : n ≤ 4*3^45
  · exact prior n hsmall
  have hex : ¬ exception n := by
    have h8 : 8 ≤ (4:ℕ)*3^45 := by decide
    intro he
    unfold exception at he
    rcases he with he | he | he <;> omega
  have hdirty : ¬ clean n := by
    obtain hEven | hOdd := Nat.even_or_odd n
    · by_cases hI : n < 2*3^46
      · exact hit_not_clean (scanI n hEven (by omega) hI)
      · by_cases hEndI : n = 2*3^46
        · rw [hEndI]
          exact fun hc => hc 48 endI_digit
        · by_cases hII : n < 3^47
          · exact hit_not_clean (scanII n hEven (by omega) hII)
          · apply hit_not_clean (endInterval n ?_)
            have hn₀ : (3:ℤ)^47 ≤ (n:ℤ) := by exact_mod_cast (show (3:ℕ)^47 ≤ n by omega)
            have hn₁ : (n:ℤ) ≤ (3:ℤ)^47+(3:ℤ)^27-1 := by
              norm_num at hn ⊢
              omega
            rw [abs_of_nonneg (sub_nonneg.mpr hn₀)]
            omega
    · exact hit_not_clean (coverage_oddUnits n hOdd)
  exact iff_of_false hdirty hex

#print axioms scanII_cutoff
#print axioms paper3_coverage

end Erdos406
