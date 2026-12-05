import Erdos406.Paper4Triangle
import Erdos406.Paper4Primitive
import Erdos406.Paper4Count
import Erdos406.Paper4Block

namespace Erdos406

/-- The two explicit conclusions after the primitive Fourier bound. -/
theorem quartic_uniform_count_and_block_from_primitive
    (hPrimitive : ∀ (r : ℕ) (t : ℤ), 1 ≤ r → ¬ (3 : ℤ) ∣ t →
      ‖primitive r t‖ ≤ p4Beta*p4A^r)
    (start N : ℕ) (hN : 1 ≤ N) :
    (unresolved (quarticDepth N) start N : ℝ) ≤
      (260/100 : ℝ) * (N : ℝ) ^ (1 - quarticAlpha) ∧
    (3 ≤ (N : ℝ) ^ quarticAlpha →
      ∃ j c : ℕ, let L : ℕ := 3^j
        (L : ℝ) ≤ (N : ℝ)^quarticAlpha/3 ∧
        (N : ℝ)^quarticAlpha/3 < ((3*L : ℕ) : ℝ) ∧
        (N : ℝ)^quarticAlpha/9 < (L : ℝ) ∧
        start ≤ c*L ∧ (c+1)*L ≤ start+N ∧
        ∀ n : ℕ, c*L ≤ n → n < (c+1)*L → ¬ bad (quarticDepth N) n) := by
  have hcount :=
    quartic_count_from_triangle (quartic_triangle_from_primitive hPrimitive) start N hN
  exact ⟨hcount, quartic_block_from_count start N hN hcount⟩

/-- The paper's triangle estimate with its primitive bound discharged. -/
theorem quartic_triangle : triBound :=
  quartic_triangle_from_primitive quartic_primitive

/-- Theorem 1, parts 1 and 2, for the quartic parameter. -/
theorem quartic_uniform_count_and_block (start N : ℕ) (hN : 1 ≤ N) :
    (unresolved (quarticDepth N) start N : ℝ) ≤
      (260/100 : ℝ) * (N : ℝ) ^ (1 - quarticAlpha) ∧
    (3 ≤ (N : ℝ) ^ quarticAlpha →
      ∃ j c : ℕ, let L : ℕ := 3^j
        (L : ℝ) ≤ (N : ℝ)^quarticAlpha/3 ∧
        (N : ℝ)^quarticAlpha/3 < ((3*L : ℕ) : ℝ) ∧
        (N : ℝ)^quarticAlpha/9 < (L : ℝ) ∧
        start ≤ c*L ∧ (c+1)*L ≤ start+N ∧
        ∀ n : ℕ, c*L ≤ n → n < (c+1)*L → ¬ bad (quarticDepth N) n) :=
  quartic_uniform_count_and_block_from_primitive quartic_primitive start N hN

#print axioms quartic_triangle
#print axioms quartic_uniform_count_and_block
#print axioms quartic_uniform_count_and_block_from_primitive
end Erdos406
