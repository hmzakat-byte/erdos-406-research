import Erdos406.Paper4DepthLimit
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Erdos406

/-- The power saving at the paper's depth for a base `D`. -/
noncomputable def alphaAt (D : ℝ) : ℝ := Real.log (3/2) / Real.log D

@[simp] theorem alphaAt_quarticD : alphaAt quarticD = quarticAlpha := rfl

theorem quarticD_lower : (2678 / 1000 : ℝ) < quarticD := by
  unfold quarticD quadRho
  have h : (2678 / 3000 : ℝ) < Real.sqrt (79705 / 100000 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem quadraticD_lower : (2678/1000 : ℝ) < 3 * Real.sqrt (4/5:ℝ) := by
  have h : (2678/3000:ℝ) < Real.sqrt (4/5:ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem alphaAt_bounds (D : ℝ) (hD : (2678/1000:ℝ) < D) :
    0 < alphaAt D ∧ alphaAt D < 1 / 2 := by
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  unfold alphaAt
  constructor
  · exact div_pos (Real.log_pos (by norm_num)) hlogD
  · apply (div_lt_iff₀ hlogD).2
    have h := Real.log_lt_log (x := (3/2:ℝ)^2) (y := D)
      (by norm_num) (by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith

theorem quarticAlpha_bounds : 0 < quarticAlpha ∧ quarticAlpha < 1 / 2 :=
  alphaAt_bounds quarticD quarticD_lower

private theorem dRpowAlpha (D : ℝ) (hD : 1 < D) : D ^ alphaAt D = (3/2:ℝ) := by
  have hD0 := zero_lt_one.trans hD
  rw [Real.rpow_def_of_pos hD0, alphaAt]
  have hn := ne_of_gt (Real.log_pos hD)
  have h : Real.log D * (Real.log (3/2) / Real.log D) =
      Real.log (3/2) := by field_simp
  rw [h, Real.exp_log (by norm_num : (0:ℝ) < 3/2)]

private theorem dRpowComplement (D : ℝ) (hD : 1 < D) :
    D ^ (1 - alphaAt D) = D * (2/3:ℝ) := by
  rw [Real.rpow_sub (zero_lt_one.trans hD), Real.rpow_one, dRpowAlpha D hD]
  ring

private theorem depthBrackets (D : ℝ) (hD : 1 < D) (N : ℕ) (hN : 1 ≤ N) :
    D ^ depthAt D N ≤ (N : ℝ) ∧ (N : ℝ) < D ^ (depthAt D N + 1) := by
  have dPositive : 0 < D := zero_lt_one.trans hD
  have logDPositive : 0 < Real.log D := Real.log_pos hD
  let k := depthAt D N
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hz : 0 ≤ Real.log (N : ℝ) / Real.log D :=
    div_nonneg (Real.log_nonneg hN₁) logDPositive.le
  have hLo : (k : ℝ) ≤ Real.log (N : ℝ) / Real.log D := Nat.floor_le hz
  have hHi : Real.log (N : ℝ) / Real.log D < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  change D ^ k ≤ (N : ℝ) ∧ (N : ℝ) < D ^ (k + 1)
  constructor
  · have hb := (le_div_iff₀ logDPositive).mp hLo
    calc
      D^k = Real.exp (Real.log D * (k : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos dPositive]
      _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (N : ℝ) := Real.exp_log hN₀
  · have hb := (div_lt_iff₀ logDPositive).mp hHi
    calc
      (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hN₀).symm
      _ < Real.exp (Real.log D * ((k + 1 : ℕ) : ℝ)) := by
        apply Real.exp_lt_exp.mpr
        push_cast
        linarith
      _ = D^(k + 1) := by
        rw [← Real.rpow_def_of_pos dPositive, Real.rpow_natCast]

/-- Numerical endpoint step in Paper 4. The exponent is evaluated at the stated floor. -/
theorem normalize_count_at (D : ℝ) (hD : (2678/1000:ℝ) < D) (N : ℕ) (hN : 1 ≤ N) :
    (4 / 3 : ℝ) * ((N : ℝ) * (2 / 3 : ℝ)^depthAt D N +
      (794 / 1000 : ℝ) * (D * (2/3:ℝ))^depthAt D N) ≤
    (260 / 100 : ℝ) * (N : ℝ) ^ (1 - alphaAt D) := by
  let A := D * (2/3:ℝ)
  let k := depthAt D N
  have hD₁ : 1 < D := by linarith
  have dPositive : 0 < D := zero_lt_one.trans hD₁
  have logDPositive : 0 < Real.log D := Real.log_pos hD₁
  let t : ℝ := (N : ℝ) / D^k
  let u := Real.log t / Real.log D
  have hq : 0 < D^k := pow_pos dPositive k
  obtain ⟨hl, hh⟩ := depthBrackets D hD₁ N hN
  change D^k ≤ (N : ℝ) at hl
  change (N : ℝ) < D^(k+1) at hh
  have ht₁ : 1 ≤ t := (le_div_iff₀ hq).2 (by simpa using hl)
  have htD : t ≤ D := (div_le_iff₀ hq).2 (by
    rw [pow_succ] at hh
    simpa [mul_comm] using hh.le)
  have htPos : 0 < t := by linarith
  have hu₀ : 0 ≤ u := div_nonneg (Real.log_nonneg ht₁) logDPositive.le
  have hu₁ : u ≤ 1 := (div_le_iff₀ logDPositive).2 (by
    simpa using Real.log_le_log htPos htD)
  have huEq : u * Real.log D = Real.log t :=
    div_mul_cancel₀ _ (ne_of_gt logDPositive)
  have hChord (p : ℝ) : t^p ≤ (1-u) + u * D^p := by
    have h0 := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (Real.log D * p)) (sub_nonneg.mpr hu₁) hu₀
      (show 1-u+u=1 by ring)
    change Real.exp ((1-u)*0 + u*(Real.log D * p)) ≤
      (1-u)*Real.exp 0 + u*Real.exp (Real.log D * p) at h0
    rw [mul_zero, zero_add, ← mul_assoc, huEq, ← Real.rpow_def_of_pos htPos,
      Real.exp_zero, mul_one, ← Real.rpow_def_of_pos dPositive] at h0
    exact h0
  have hEnd₁ : (4/3 : ℝ)*(1 + 794/1000) ≤ 260/100 := by norm_num
  have hEndD : (4/3 : ℝ)*(D^(alphaAt D) +
      (794/1000)*D^(alphaAt D-1)) ≤ 260/100 := by
    rw [Real.rpow_sub dPositive, dRpowAlpha D hD₁, Real.rpow_one]
    have h : (3/2 : ℝ)/D ≤ (3/2)/(2678/1000) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD.le
    linarith
  have hConv : (4/3 : ℝ)*(t^(alphaAt D)+(794/1000)*t^(alphaAt D-1)) ≤ 260/100 := by
    calc
      _ ≤ (4/3 : ℝ)*((1-u)+u*D^(alphaAt D) +
          (794/1000)*((1-u)+u*D^(alphaAt D-1))) := by
        have h1 := hChord (alphaAt D)
        have h2 := hChord (alphaAt D-1)
        linarith
      _ = (1-u)*((4/3 : ℝ)*(1 + 794/1000)) +
          u*((4/3 : ℝ)*(D^(alphaAt D) + (794/1000)*D^(alphaAt D-1))) := by ring
      _ ≤ (1-u)*(260/100 : ℝ) + u*(260/100 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hEnd₁ (sub_nonneg.mpr hu₁))
          (mul_le_mul_of_nonneg_left hEndD hu₀)
      _ = _ := by ring
  have hNorm : (4/3 : ℝ)*(t + 794/1000) ≤ (260/100)*t^(1-alphaAt D) := by
    have h := mul_le_mul_of_nonneg_right hConv (Real.rpow_nonneg htPos.le (1-alphaAt D))
    have hp : t^(alphaAt D) * t^(1-alphaAt D) = t := by
      rw [← Real.rpow_add htPos, show alphaAt D + (1-alphaAt D) = 1 by ring, Real.rpow_one]
    have hq' : t^(alphaAt D-1) * t^(1-alphaAt D) = 1 := by
      rw [← Real.rpow_add htPos, show (alphaAt D-1) + (1-alphaAt D) = 0 by ring, Real.rpow_zero]
    rw [mul_assoc, add_mul, mul_assoc (794/1000 : ℝ), hp, hq'] at h
    simpa only [mul_one] using h
  have hNt : t * D^k = (N : ℝ) := div_mul_cancel₀ _ (ne_of_gt hq)
  have hScaling : (N : ℝ) * (2/3 : ℝ)^k = t*A^k := by
    dsimp only [A]
    rw [← hNt, mul_pow]
    ring
  have hNpower : (N : ℝ) ^ (1-alphaAt D) = t^(1-alphaAt D) * A^k := by
    rw [← hNt, Real.mul_rpow (by linarith : 0 ≤ t) hq.le,
      ← Real.rpow_natCast_mul dPositive.le, mul_comm (k : ℝ),
      Real.rpow_mul_natCast dPositive.le, dRpowComplement D hD₁]
  change (4/3 : ℝ) * ((N : ℝ)*(2/3 : ℝ)^k + (794/1000 : ℝ)*A^k) ≤
    (260/100 : ℝ) * (N : ℝ)^(1-alphaAt D)
  rw [hScaling, hNpower]
  have hA : 0 ≤ A^k := pow_nonneg (by dsimp [A]; positivity) _
  have h := mul_le_mul_of_nonneg_right hNorm hA
  linarith only [h]

/-- The numerical normalization at the quartic base. -/
theorem quartic_normalize_count (N : ℕ) (hN : 1 ≤ N) :
    (4 / 3 : ℝ) * ((N : ℝ) * (2 / 3 : ℝ)^quarticDepth N +
      (794 / 1000 : ℝ) * p4A^quarticDepth N) ≤
    (260 / 100 : ℝ) * (N : ℝ) ^ (1 - quarticAlpha) := by
  have hA : quarticD * (2/3:ℝ) = p4A := by unfold quarticD p4A; ring
  simpa only [depthAt_quarticD, alphaAt_quarticD, hA] using
    normalize_count_at quarticD quarticD_lower N hN

end Erdos406

#print axioms Erdos406.alphaAt_quarticD
#print axioms Erdos406.quarticD_lower
#print axioms Erdos406.quadraticD_lower
#print axioms Erdos406.alphaAt_bounds
#print axioms Erdos406.normalize_count_at
#print axioms Erdos406.quarticAlpha_bounds
#print axioms Erdos406.quartic_normalize_count
