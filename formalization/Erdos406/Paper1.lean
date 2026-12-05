import Erdos406.Definitions
import Erdos406.Paper1Lookup
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq

namespace Erdos406

theorem band_decompose (s : ℕ) (lo : 3^45 ≤ s) (hi : s < 2 * 3^45) :
    ∃ r u : ℕ, r < 3^27 ∧ u < 3^18 ∧ s = 3^45 + r + 3^27*u := by
  let d := s - 3^45
  let r := d % 3^27
  let u := d / 3^27
  have hr : r < 3^27 := Nat.mod_lt _ (by decide)
  have hd : d < 3^45 := by dsimp [d]; omega
  have hu : u < 3^18 := by
    change d / 3^27 < 3^18
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < (3:ℕ)^27)).2
    rw [← pow_add]
    exact hd
  refine ⟨r, u, hr, hu, ?_⟩
  have he : r + 3^27*u = d := Nat.mod_add_div d (3^27)
  have hs : s = 3^45 + d := by dsimp [d]; omega
  calc
    s = 3^45 + d := hs
    _ = 3^45 + r + 3^27*u := by rw [← he, Nat.add_assoc]

private theorem paper1_oddUnits (n : ℕ) (h : Odd n) :
    hasTwoThrough n 0 := by
  obtain ⟨s, hs⟩ := h
  refine ⟨0, le_rfl, ?_⟩
  have h4 : Nat.ModEq 3 (4^s) 1 := by
    simpa using (show Nat.ModEq 3 4 1 by decide).pow s
  simpa [ternaryDigit, hs, pow_add, pow_mul, Nat.ModEq, show (2:ℕ)^2 = 4 by decide] using
    h4.mul_right (2:ℕ)

private theorem paper1_endpoint (i : ℕ) :
    ternaryDigit (2^(4*3^i)) (i+1) = 2 := Band.endpoint i

theorem paper1_coverage
    (prior : ∀ n : ℕ, n ≤ 2*3^45 → (clean n ↔ exception n))
    (band : ∀ s : ℕ, 3^45 ≤ s → s < 2*3^45 → hasTwoThrough (2*s) 175)
    (n : ℕ) (hn : n ≤ 4*3^45) : clean n ↔ exception n := by
  by_cases hsmall : n ≤ 2*3^45
  · exact prior n hsmall
  have hex : ¬ exception n := by
    have h8 : 8 ≤ (2:ℕ)*3^45 := by decide
    intro he
    unfold exception at he
    rcases he with he | he | he <;> omega
  have hdirty : ¬ clean n := by
    intro hc
    obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' n
    · by_cases hend : n = 4*3^45
      · rw [hend] at hc
        exact hc (45+1) (paper1_endpoint 45)
      · obtain ⟨j, _, hj⟩ := band s (by omega) (by omega)
        exact hc j (hs.symm ▸ hj)
    · obtain ⟨j, _, hj⟩ := paper1_oddUnits n ⟨s, hs⟩
      exact hc j hj
  exact iff_of_false hdirty hex

#print axioms band_decompose
#print axioms paper1_coverage

end Erdos406
