import Erdos406.Paper4Normalize
import Erdos406.Paper4Smoothing

namespace Erdos406

/-- Apply the interval smoothing estimate at the depth for a larger base. -/
theorem count_at_from_triangle (D : ℝ) (hD : (2678/1000:ℝ) < D)
    (hA : p4A ≤ D*(2/3:ℝ)) (hTriangle : triBound) (start N : ℕ) (hN : 1 ≤ N) :
    (unresolved (depthAt D N) start N : ℝ) ≤
      (260/100:ℝ) * (N : ℝ)^(1-alphaAt D) := by
  let k := depthAt D N
  obtain ⟨c,d,hLower⟩ := quartic_smoothing_lower k start N hN
  have hc := (abs_lt.mp (hTriangle k N c hN)).2
  have hd := (abs_lt.mp (hTriangle k N d hN)).2
  have hNorm := normalize_count_at D hD N hN
  change (4/3 : ℝ) * ((N : ℝ)*(2/3:ℝ)^k +
    (794/1000:ℝ)*(D*(2/3:ℝ))^k) ≤ (260/100:ℝ)*(N:ℝ)^(1-alphaAt D) at hNorm
  have hpow : p4A^k ≤ (D*(2/3:ℝ))^k :=
    pow_le_pow_left₀ (by unfold p4A; positivity) hA _
  have hErr := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 794/1000)
  change (unresolved k start N : ℝ) ≤ (260/100:ℝ)*(N:ℝ)^(1-alphaAt D)
  linarith only [hLower,hc,hd,hNorm,hErr]

theorem quartic_count_from_triangle (hTriangle : triBound) (start N : ℕ) (hN : 1 ≤ N) :
    (unresolved (quarticDepth N) start N : ℝ) ≤
      (260 / 100 : ℝ) * (N : ℝ) ^ (1 - quarticAlpha) := by
  have hA : p4A = quarticD*(2/3:ℝ) := by unfold p4A quarticD; ring
  exact count_at_from_triangle quarticD quarticD_lower hA.le hTriangle start N hN

end Erdos406

#print axioms Erdos406.count_at_from_triangle
#print axioms Erdos406.quartic_count_from_triangle
