import Erdos406.Paper4DepthLimit
import Erdos406.Paper4RawFourier

/-! Theorem 1(4): uniform relative asymptotics in the starting exponent. -/

open Filter
open scoped Topology

namespace Erdos406

private theorem relative_error (x M N p d E : ℝ)
    (hN : 0 < N) (hp : 0 < p) (hd : 0 < d)
    (hM : |M-N/2| ≤ 1) (herr : |x-M*p/d| ≤ E) :
    |x/((1/(2*d))*N*p)-1| ≤ (2*d)*E/(N*p)+2/N := by
  let den : ℝ := (1/(2*d))*N*p
  have hden : 0 < den := by dsimp [den]; positivity
  have hdiff : x-den = (x-M*p/d)+(M-N/2)*(p/d) := by
    dsimp [den]
    field_simp [hd.ne']
    ring
  have hbound : |x-den| ≤ E+p/d := by
    calc
      _ ≤ |x-M*p/d| + |(M-N/2)*(p/d)| := by
        rw [hdiff]
        exact abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p/d)]
        exact add_le_add herr (by simpa using
          mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ p/d))
  have hx : x/den-1 = (x-den)/den := by rw [sub_div, div_self hden.ne']
  change |x/den-1| ≤ _
  calc
    _ = |x-den|/den := by rw [hx, abs_div, abs_of_pos hden]
    _ ≤ (E+p/d)/den := div_le_div_of_nonneg_right hbound hden.le
    _ = _ := by
      dsimp [den]
      field_simp [hd.ne', hN.ne', hp.ne']
      ring

private theorem asymptotic_envelope {D : ℝ} (hD : p4DStar < D) :
    Tendsto (fun N : ℕ =>
      11 * ((1+((depthAt D N + 1 : ℕ):ℝ)*Real.log 3) *
        p4DStar^(depthAt D N)/(N:ℝ)) + 2/(N:ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) := by
    exact (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      tendsto_natCast_atTop_atTop
  have htwo : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 (2:ℝ)) := tendsto_const_nhds
  have hinv' : Tendsto (fun N : ℕ => (2:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using htwo.mul hinv
  have hdepth := p4_depth_limit hD
  have heleven : Tendsto (fun _ : ℕ => (11:ℝ)) atTop (𝓝 (11:ℝ)) := tendsto_const_nhds
  have hmul := heleven.mul hdepth
  simpa only [mul_zero, zero_add] using hmul.add hinv'

/-- Both asymptotics, with a threshold independent of the starting exponent. -/
theorem p4_uniform_asymptotics (D : ℝ) (hD : p4DStar < D) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ start : ℕ,
      let k := depthAt D N
      |(unresolved k start N : ℝ) / ((1/2:ℝ)*(N:ℝ)*(2/3:ℝ)^k) - 1| < ε ∧
      |(firstHitCount k start N : ℝ) / ((1/6:ℝ)*(N:ℝ)*(2/3:ℝ)^k) - 1| < ε := by
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    ((asymptotic_envelope hD).eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 1, fun N hN start => ?_⟩
  let k := depthAt D N
  let p := (2/3:ℝ)^k
  let M := (evenCount start N : ℝ)
  let B := 1+((k+1:ℕ):ℝ)*Real.log 3
  let R := B*p4DStar^k/(N:ℝ)
  have hNpos : 0 < (N:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hN))
  have hp : 0 < p := by dsimp [p]; positivity
  have hA : 0 ≤ p4AStar := by unfold p4AStar; positivity
  have hlog : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ R := by
    dsimp [R]
    exact div_nonneg (mul_nonneg hB (pow_nonneg (le_of_lt (zero_lt_one.trans one_lt_p4DStar)) _)) hNpos.le
  have hDA : p4AStar/(2/3:ℝ) = p4DStar := by
    unfold p4AStar p4DStar
    ring
  have hscale (d e : ℝ) :
      (2*d)*(e*B*p4AStar^k)/((N:ℝ)*p) = (2*d*e)*R := by
    have H : p4AStar^k/p = p4DStar^k := by
      dsimp [p]
      rw [← div_pow, hDA]
    calc
      _ = (2*d*e)*B*(p4AStar^k/p)/(N:ℝ) := by
        field_simp [hNpos.ne', hp.ne']
        ring
      _ = _ := by rw [H]; dsimp [R]; ring
  have hM : |M-(N:ℝ)/2| ≤ 1 := evenCount_half start N
  have hB' : 1+(k:ℝ)*Real.log 3 ≤ B := by
    dsimp [B]
    push_cast
    linarith
  have hC : |(unresolved k start N : ℝ)-M*p/1| ≤
      (120/100:ℝ)*B*p4AStar^k := by
    simp only [div_one]
    exact (quartic_raw_count k start N).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB' (by norm_num)) (pow_nonneg hA _))
  have hF : |(firstHitCount k start N : ℝ)-M*p/3| ≤
      (174/100:ℝ)*B*p4AStar^k := quartic_raw_hit k start N
  have hC' := relative_error _ _ _ _ 1 _ hNpos hp (by norm_num) hM hC
  have hF' := relative_error _ _ _ _ 3 _ hNpos hp (by norm_num) hM hF
  rw [hscale] at hC' hF'
  have hsmall : 11*R+2/(N:ℝ) < ε := hN₀ N (le_trans (le_max_left N₀ 1) hN)
  constructor
  · have hb := hC'.trans (show (2*1*(120/100):ℝ)*R+2/(N:ℝ) ≤
        11*R+2/(N:ℝ) by nlinarith)
    simpa only [mul_one] using hb.trans_lt hsmall
  · have hb := hF'.trans (show (2*3*(174/100):ℝ)*R+2/(N:ℝ) ≤
        11*R+2/(N:ℝ) by nlinarith)
    have hden : (1/(2*(3:ℝ))) = 1/6 := by norm_num
    simpa only [hden] using hb.trans_lt hsmall

theorem quartic_uniform_asymptotics :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ start : ℕ,
      let k := quarticDepth N
      |(unresolved k start N : ℝ) / ((1/2:ℝ)*(N:ℝ)*(2/3:ℝ)^k) - 1| < ε ∧
      |(firstHitCount k start N : ℝ) / ((1/6:ℝ)*(N:ℝ)*(2/3:ℝ)^k) - 1| < ε :=
  p4_uniform_asymptotics quarticD p4DStar_lt_quarticD

theorem quadratic_uniform_asymptotics :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ start : ℕ,
      let k := depthAt (3 * Real.sqrt (4/5:ℝ)) N
      |(unresolved k start N : ℝ) / ((1/2:ℝ)*(N:ℝ)*(2/3:ℝ)^k) - 1| < ε ∧
      |(firstHitCount k start N : ℝ) / ((1/6:ℝ)*(N:ℝ)*(2/3:ℝ)^k) - 1| < ε :=
  p4_uniform_asymptotics _ p4DStar_lt_quadraticD

#print axioms p4_uniform_asymptotics
#print axioms quartic_uniform_asymptotics
#print axioms quadratic_uniform_asymptotics

end Erdos406
