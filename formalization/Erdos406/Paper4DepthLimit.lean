import Erdos406.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Filter
open scoped Topology

namespace Erdos406

noncomputable section

/-- The depth prescribed by the paper for the base `D`. -/
def depthAt (D : ℝ) (N : ℕ) : ℕ :=
  ⌊Real.log (N : ℝ) / Real.log D⌋₊

@[simp] theorem depthAt_quarticD (N : ℕ) :
    depthAt quarticD N = quarticDepth N := rfl

/-- The smaller base used to bound the relative Fourier error. -/
def p4DStar : ℝ := 3 * Real.sqrt (79704/100000)

theorem p4DStar_eq :
    p4DStar = (3/2:ℝ) * (2 * Real.sqrt (79704/100000)) := by
  unfold p4DStar
  ring

theorem one_lt_p4DStar : 1 < p4DStar := by
  have hs : (1/3:ℝ) < Real.sqrt (79704/100000) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold p4DStar
  linarith

theorem p4DStar_lt_quarticD : p4DStar < quarticD := by
  unfold p4DStar quarticD quadRho
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem p4DStar_lt_quadraticD :
    p4DStar < 3 * Real.sqrt (4/5:ℝ) := by
  unfold p4DStar
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- A positive exponent and an explicit upper bound for the relative Fourier error. -/
theorem p4_depth_error_bound {D : ℝ} (hD : p4DStar < D) (N : ℕ) (hN : 1 ≤ N) :
    let η := 1 - Real.log p4DStar / Real.log D
    0 < η ∧
      (1 + ((depthAt D N + 1 : ℕ) : ℝ) * Real.log 3) * p4DStar ^ depthAt D N / (N : ℝ) ≤
        (1 + Real.log 3 + (Real.log 3 / Real.log D) * Real.log (N : ℝ)) * (N : ℝ) ^ (-η) := by
  let k := depthAt D N
  let a := Real.log p4DStar / Real.log D
  change 0 < 1-a ∧ (1 + ((k+1:ℕ):ℝ)*Real.log 3)*p4DStar^k / (N:ℝ) ≤
    (1+Real.log 3 + (Real.log 3/Real.log D)*Real.log (N:ℝ))*(N:ℝ)^(-(1-a))
  have hs : 0 < p4DStar := zero_lt_one.trans one_lt_p4DStar
  have hds := Real.log_lt_log hs hD
  have hlD : 0 < Real.log D := Real.log_pos (one_lt_p4DStar.trans hD)
  have hlStar : 0 ≤ Real.log p4DStar := Real.log_nonneg one_lt_p4DStar.le
  have hη : 0 < 1-a := sub_pos.mpr ((div_lt_one hlD).2 hds)
  refine ⟨hη, ?_⟩
  have hN₁ : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hN₀ : (0:ℝ) < (N:ℝ) := zero_lt_one.trans_le hN₁
  have hk : (k:ℝ) ≤ Real.log (N:ℝ) / Real.log D :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hN₁) hlD.le)
  have hPow : p4DStar^k ≤ (N:ℝ)^a := by
    calc
      _ = Real.exp (Real.log p4DStar * (k:ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hs]
      _ ≤ Real.exp (Real.log p4DStar * (Real.log (N:ℝ)/Real.log D)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hlStar)
      _ = _ := by
        rw [Real.rpow_def_of_pos hN₀]
        congr 1
        dsimp [a]
        ring
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hCoeff :
      1 + ((k+1:ℕ):ℝ)*Real.log 3 ≤
        1 + Real.log 3 + (Real.log 3/Real.log D)*Real.log (N:ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ 1 + (Real.log (N:ℝ)/Real.log D+1)*Real.log 3 :=
        add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add_right hk 1) hlog3) 1
      _ = _ := by ring
  have hNonneg : 0 ≤ 1 + ((k+1:ℕ):ℝ)*Real.log 3 :=
    add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hlog3)
  calc
    _ ≤ (1+Real.log 3 + (Real.log 3/Real.log D)*Real.log (N:ℝ)) * (N:ℝ)^a / (N:ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul hCoeff hPow (pow_nonneg hs.le _) (hNonneg.trans hCoeff)) hN₀.le
    _ = _ := by
      rw [show -(1-a) = a-1 by ring, Real.rpow_sub hN₀, Real.rpow_one, mul_div_assoc]

/-- At the depth prescribed by either larger base, the normalized error tends to zero. -/
theorem p4_depth_limit {D : ℝ} (hD : p4DStar < D) :
    Tendsto (fun N : ℕ =>
      (1 + ((depthAt D N + 1 : ℕ) : ℝ) * Real.log 3) * p4DStar ^ depthAt D N / (N : ℝ))
      atTop (𝓝 0) := by
  let η := 1 - Real.log p4DStar / Real.log D
  have hη : 0 < η := (p4_depth_error_bound hD 1 le_rfl).1
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ => (n:ℝ)^(-η)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη).comp hCast
  have hB : Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)^η) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.comp hCast
  have hC : Tendsto (fun n : ℕ => Real.log (n:ℝ)*(n:ℝ)^(-η)) atTop (𝓝 0) := by
    refine hB.congr' (Eventually.of_forall fun n => ?_)
    change Real.log (n:ℝ)/(n:ℝ)^η = Real.log (n:ℝ)*(n:ℝ)^(-η)
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hUpper : Tendsto (fun n : ℕ =>
      (1+Real.log 3)*(n:ℝ)^(-η) +
        (Real.log 3/Real.log D)*(Real.log (n:ℝ)*(n:ℝ)^(-η))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (Tendsto.const_mul (1+Real.log 3) hA).add (Tendsto.const_mul (Real.log 3/Real.log D) hC)
  refine squeeze_zero' ?_ ?_ hUpper
  · apply Eventually.of_forall
    intro N
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hstar : 0 ≤ p4DStar := le_trans zero_le_one one_lt_p4DStar.le
    exact div_nonneg
      (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hlog3))
        (pow_nonneg hstar _)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    calc
      _ ≤ (1+Real.log 3+(Real.log 3/Real.log D)*Real.log (N:ℝ))*(N:ℝ)^(-η) :=
        (p4_depth_error_bound hD N hN).2
      _ = _ := by ring

end

end Erdos406

#print axioms Erdos406.depthAt_quarticD
#print axioms Erdos406.p4DStar_eq
#print axioms Erdos406.one_lt_p4DStar
#print axioms Erdos406.p4DStar_lt_quarticD
#print axioms Erdos406.p4DStar_lt_quadraticD
#print axioms Erdos406.p4_depth_error_bound
#print axioms Erdos406.p4_depth_limit
