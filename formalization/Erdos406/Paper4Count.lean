import Erdos406.Paper4Normalize
import Erdos406.Paper4Smoothing

namespace Erdos406

theorem quartic_count_from_triangle (hTriangle : triBound) (start N : ℕ) (hN : 1 ≤ N) :
    (unresolved (quarticDepth N) start N : ℝ) ≤
      (260 / 100 : ℝ) * (N : ℝ) ^ (1 - quarticAlpha) := by
  let k := quarticDepth N
  obtain ⟨c,d,hLower⟩ := quartic_smoothing_lower k start N hN
  have hc := (abs_lt.mp (hTriangle k N c hN)).2
  have hd := (abs_lt.mp (hTriangle k N d hN)).2
  have hNorm := quartic_normalize_count N hN
  change (4 / 3 : ℝ) * ((N : ℝ) * (2 / 3 : ℝ)^k +
    (794 / 1000 : ℝ) * p4A^k) ≤ (260 / 100 : ℝ) * (N : ℝ) ^ (1 - quarticAlpha) at hNorm
  change (unresolved k start N : ℝ) ≤ (260 / 100 : ℝ) * (N : ℝ) ^ (1 - quarticAlpha)
  linarith only [hLower,hc,hd,hNorm]

end Erdos406

#print axioms Erdos406.quartic_count_from_triangle
