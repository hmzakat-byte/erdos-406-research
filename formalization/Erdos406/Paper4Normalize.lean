import Erdos406.Definitions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Erdos406

private theorem dLowerBound : (2678 / 1000 : ℝ) < quarticD := by
  unfold quarticD quadRho
  have h : (2678 / 3000 : ℝ) < Real.sqrt (79705 / 100000 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private theorem dPositive : 0 < quarticD := by linarith [dLowerBound]

private theorem logDPositive : 0 < Real.log quarticD :=
  Real.log_pos (by linarith [dLowerBound])

theorem quarticAlpha_bounds : 0 < quarticAlpha ∧ quarticAlpha < 1 / 2 := by
  unfold quarticAlpha
  constructor
  · exact div_pos (Real.log_pos (by norm_num)) logDPositive
  · apply (div_lt_iff₀ logDPositive).2
    have h := Real.log_lt_log (x := (3 / 2 : ℝ)^2) (y := quarticD)
      (by norm_num) (by nlinarith [dLowerBound])
    rw [Real.log_pow] at h
    norm_num at h
    linarith

private theorem dRpowAlpha : quarticD ^ quarticAlpha = (3 / 2 : ℝ) := by
  rw [Real.rpow_def_of_pos dPositive, quarticAlpha]
  have hn := ne_of_gt logDPositive
  have h : Real.log quarticD * (Real.log (3 / 2) / Real.log quarticD) =
      Real.log (3 / 2) := by field_simp
  rw [h, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]

private theorem dRpowComplement : quarticD ^ (1 - quarticAlpha) = p4A := by
  rw [Real.rpow_sub dPositive, Real.rpow_one, dRpowAlpha]
  unfold quarticD p4A
  ring

private theorem depthBrackets (N : ℕ) (hN : 1 ≤ N) :
    quarticD ^ quarticDepth N ≤ (N : ℝ) ∧ (N : ℝ) < quarticD ^ (quarticDepth N + 1) := by
  let k := quarticDepth N
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hz : 0 ≤ Real.log (N : ℝ) / Real.log quarticD :=
    div_nonneg (Real.log_nonneg hN₁) logDPositive.le
  have hLo : (k : ℝ) ≤ Real.log (N : ℝ) / Real.log quarticD := Nat.floor_le hz
  have hHi : Real.log (N : ℝ) / Real.log quarticD < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  change quarticD ^ k ≤ (N : ℝ) ∧ (N : ℝ) < quarticD ^ (k + 1)
  constructor
  · have hb := (le_div_iff₀ logDPositive).mp hLo
    calc
      quarticD^k = Real.exp (Real.log quarticD * (k : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos dPositive]
      _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (N : ℝ) := Real.exp_log hN₀
  · have hb := (div_lt_iff₀ logDPositive).mp hHi
    calc
      (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hN₀).symm
      _ < Real.exp (Real.log quarticD * ((k + 1 : ℕ) : ℝ)) := by
        apply Real.exp_lt_exp.mpr
        push_cast
        linarith
      _ = quarticD^(k + 1) := by
        rw [← Real.rpow_def_of_pos dPositive, Real.rpow_natCast]

/-- Numerical endpoint step in Paper 4. The exponent is evaluated at the stated floor. -/
theorem quartic_normalize_count (N : ℕ) (hN : 1 ≤ N) :
    (4 / 3 : ℝ) * ((N : ℝ) * (2 / 3 : ℝ)^quarticDepth N +
      (794 / 1000 : ℝ) * p4A^quarticDepth N) ≤
    (260 / 100 : ℝ) * (N : ℝ) ^ (1 - quarticAlpha) := by
  let k := quarticDepth N
  let t : ℝ := (N : ℝ) / quarticD^k
  let u := Real.log t / Real.log quarticD
  have hq : 0 < quarticD^k := pow_pos dPositive k
  have hD₁ : 1 < quarticD := by linarith [dLowerBound]
  obtain ⟨hl, hh⟩ := depthBrackets N hN
  change quarticD^k ≤ (N : ℝ) at hl
  change (N : ℝ) < quarticD^(k+1) at hh
  have ht₁ : 1 ≤ t := (le_div_iff₀ hq).2 (by simpa using hl)
  have htD : t ≤ quarticD := (div_le_iff₀ hq).2 (by
    rw [pow_succ] at hh
    simpa [mul_comm] using hh.le)
  have htPos : 0 < t := by linarith
  have hu₀ : 0 ≤ u := div_nonneg (Real.log_nonneg ht₁) logDPositive.le
  have hu₁ : u ≤ 1 := (div_le_iff₀ logDPositive).2 (by
    simpa using Real.log_le_log htPos htD)
  have huEq : u * Real.log quarticD = Real.log t :=
    div_mul_cancel₀ _ (ne_of_gt logDPositive)
  have hChord (p : ℝ) : t^p ≤ (1-u) + u * quarticD^p := by
    have h0 := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (Real.log quarticD * p)) (sub_nonneg.mpr hu₁) hu₀
      (show 1-u+u=1 by ring)
    change Real.exp ((1-u)*0 + u*(Real.log quarticD * p)) ≤
      (1-u)*Real.exp 0 + u*Real.exp (Real.log quarticD * p) at h0
    rw [mul_zero, zero_add, ← mul_assoc, huEq, ← Real.rpow_def_of_pos htPos,
      Real.exp_zero, mul_one, ← Real.rpow_def_of_pos dPositive] at h0
    exact h0
  have hAD : p4A = quarticD * (2/3 : ℝ) := by unfold p4A quarticD; ring
  have hEnd₁ : (4/3 : ℝ)*(1 + 794/1000) ≤ 260/100 := by norm_num
  have hEndD : (4/3 : ℝ)*(quarticD^quarticAlpha +
      (794/1000)*quarticD^(quarticAlpha-1)) ≤ 260/100 := by
    rw [Real.rpow_sub dPositive, dRpowAlpha, Real.rpow_one]
    have h : (3/2 : ℝ)/quarticD ≤ (3/2)/(2678/1000) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) dLowerBound.le
    linarith
  have hConv : (4/3 : ℝ)*(t^quarticAlpha+(794/1000)*t^(quarticAlpha-1)) ≤ 260/100 := by
    calc
      _ ≤ (4/3 : ℝ)*((1-u)+u*quarticD^quarticAlpha +
          (794/1000)*((1-u)+u*quarticD^(quarticAlpha-1))) := by
        have h1 := hChord quarticAlpha
        have h2 := hChord (quarticAlpha-1)
        linarith
      _ = (1-u)*((4/3 : ℝ)*(1 + 794/1000)) +
          u*((4/3 : ℝ)*(quarticD^quarticAlpha + (794/1000)*quarticD^(quarticAlpha-1))) := by ring
      _ ≤ (1-u)*(260/100 : ℝ) + u*(260/100 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hEnd₁ (sub_nonneg.mpr hu₁))
          (mul_le_mul_of_nonneg_left hEndD hu₀)
      _ = _ := by ring
  have hNorm : (4/3 : ℝ)*(t + 794/1000) ≤ (260/100)*t^(1-quarticAlpha) := by
    have h := mul_le_mul_of_nonneg_right hConv (Real.rpow_nonneg htPos.le (1-quarticAlpha))
    have hp : t^quarticAlpha * t^(1-quarticAlpha) = t := by
      rw [← Real.rpow_add htPos, show quarticAlpha + (1-quarticAlpha) = 1 by ring, Real.rpow_one]
    have hq' : t^(quarticAlpha-1) * t^(1-quarticAlpha) = 1 := by
      rw [← Real.rpow_add htPos, show (quarticAlpha-1) + (1-quarticAlpha) = 0 by ring, Real.rpow_zero]
    rw [mul_assoc, add_mul, mul_assoc (794/1000 : ℝ), hp, hq'] at h
    simpa only [mul_one] using h
  have hNt : t * quarticD^k = (N : ℝ) := div_mul_cancel₀ _ (ne_of_gt hq)
  have hScaling : (N : ℝ) * (2/3 : ℝ)^k = t*p4A^k := by
    rw [← hNt, hAD, mul_pow]
    ring
  have hNpower : (N : ℝ) ^ (1-quarticAlpha) = t^(1-quarticAlpha) * p4A^k := by
    rw [← hNt, Real.mul_rpow (by linarith : 0 ≤ t) hq.le,
      ← Real.rpow_natCast_mul dPositive.le, mul_comm (k : ℝ),
      Real.rpow_mul_natCast dPositive.le, dRpowComplement]
  change (4/3 : ℝ) * ((N : ℝ)*(2/3 : ℝ)^k + (794/1000 : ℝ)*p4A^k) ≤
    (260/100 : ℝ) * (N : ℝ)^(1-quarticAlpha)
  rw [hScaling, hNpower]
  have hA : 0 ≤ p4A^k := pow_nonneg (by rw [hAD]; positivity) _
  have h := mul_le_mul_of_nonneg_right hNorm hA
  linarith only [h]

end Erdos406

#print axioms Erdos406.quarticAlpha_bounds
#print axioms Erdos406.quartic_normalize_count
