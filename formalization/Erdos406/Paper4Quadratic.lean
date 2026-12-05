import Erdos406.Paper4FromPrimitive

/-! Theorem 1(1–2) for the quadratic depth, using the checked quartic Fourier bound. -/

namespace Erdos406

theorem quadratic_uniform_count_and_block (start N : ℕ) (hN : 1 ≤ N) :
    let D : ℝ := 3 * Real.sqrt (4/5:ℝ)
    let k := depthAt D N
    let alpha := alphaAt D
    (unresolved k start N : ℝ) ≤ (260/100:ℝ)*(N:ℝ)^(1-alpha) ∧
    (3 ≤ (N:ℝ)^alpha →
      ∃ j c : ℕ, let L : ℕ := 3^j
        (L : ℝ) ≤ (N : ℝ)^alpha/3 ∧
        (N : ℝ)^alpha/3 < ((3*L : ℕ) : ℝ) ∧
        (N : ℝ)^alpha/9 < (L : ℝ) ∧
        start ≤ c*L ∧ (c+1)*L ≤ start+N ∧
        ∀ n : ℕ, c*L ≤ n → n < (c+1)*L → ¬ bad k n) := by
  let D : ℝ := 3*Real.sqrt (4/5:ℝ)
  let k := depthAt D N
  let alpha := alphaAt D
  have hD : (2678/1000:ℝ) < D := quadraticD_lower
  have hA : p4A ≤ D*(2/3:ℝ) := by
    have h := Real.sqrt_le_sqrt (show quadRho ≤ (4/5:ℝ) by norm_num [quadRho])
    unfold p4A D
    linarith
  have hC := count_at_from_triangle D hD hA quartic_triangle start N hN
  exact ⟨hC, block_from_count k start N alpha (alphaAt_bounds D hD).2 hN hC⟩

#print axioms quadratic_uniform_count_and_block

end Erdos406
