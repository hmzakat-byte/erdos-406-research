import Erdos406.Paper4HitCounts
import Erdos406.Paper4HitFourier
import Erdos406.Paper4RawMass

/-! Unsmoothed Fourier bounds for the clean and first-hit counts, (8) and (9). -/

open Finset
open scoped BigOperators ComplexConjugate

namespace Erdos406

open Paper4MassAux Paper4TriangleAux

noncomputable section

/-- The Fourier growth factor at the smaller quartic parameter. -/
def p4AStar : ℝ := 2 * Real.sqrt (79704 / 100000)

private def p4BetaStar : ℝ :=
  UniformBlocks.f_4 (1 / 3) / (2 * (79704 / 100000))

private lemma p4BetaStar_nonneg : 0 ≤ p4BetaStar := by
  norm_num [p4BetaStar, UniformBlocks.f_4, UniformBlocks.f4Raw, min_def]

private lemma p4BetaStar_le : p4BetaStar ≤ 746 / 1000 :=
  UniformBlocks.weightedCosine_f4_star.2.2.le

private lemma p4AStar_bounds : (1785/1000 : ℝ) ≤ p4AStar ∧ p4AStar ≤ (1789/1000 : ℝ) := by
  have hlo : (1785/2000 : ℝ) ≤ Real.sqrt (79704/100000) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : Real.sqrt (79704/100000 : ℝ) ≤ 1789/2000 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  unfold p4AStar
  constructor <;> linarith

private lemma p4AStar_nonneg : 0 ≤ p4AStar := by unfold p4AStar; positivity

private lemma raw_count_constant :
    (2/3 : ℝ)*(120/100) + p4BetaStar*p4AStar ≤ (120/100 : ℝ)*p4AStar := by
  have hb := mul_le_mul_of_nonneg_right p4BetaStar_le p4AStar_nonneg
  have ha := p4AStar_bounds.1
  linarith only [hb, ha]

private lemma raw_hit_constant :
    (120/100 : ℝ)/3 + p4BetaStar*p4AStar ≤ 174/100 := by
  have h := mul_le_mul p4BetaStar_le p4AStar_bounds.2 p4AStar_nonneg
    (by norm_num : (0:ℝ) ≤ 746/1000)
  linarith only [h]

private def rawLogFactor (k : ℕ) : ℝ := 1 + (k : ℝ) * Real.log 3

private lemma rawLogFactor_nonneg (k : ℕ) : 0 ≤ rawLogFactor k := by
  unfold rawLogFactor
  have hl : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  positivity

private lemma rawLogFactor_succ (k : ℕ) : rawLogFactor k ≤ rawLogFactor (k+1) := by
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_succ k) (Real.log_nonneg (by norm_num))) 1

private def rawCleanTotal (k M : ℕ) (a : ℤ) : ℝ :=
  ∑ j ∈ range M, clean4 k (a + (j : ℤ))

private def rawIntervalExp (q M : ℕ) (a t : ℤ) : ℂ :=
  ∑ j ∈ range M, cExp q (-t * (a + (j : ℤ)))

private lemma rawIntervalExp_norm (q M t : ℕ) (a : ℤ) :
    ‖rawIntervalExp q M a (t : ℤ)‖ = rawFourierNorm M q t := by
  have hx : rawIntervalExp q M a (t : ℤ) =
      cExp q (-(t : ℤ)*a) * conj (amplitude q M t) := by
    unfold rawIntervalExp amplitude
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [cExp_conj, ← cExp_add]
    congr 1
    ring
  rw [hx, norm_mul, exp_norm, one_mul, Complex.norm_conj, rawFourierNorm]

private def rawPrimitiveError (r M : ℕ) (a : ℤ) : ℂ :=
  (∑ t ∈ (range (3^r)).filter (fun t => ¬ 3 ∣ t),
    primitive r (t : ℤ) * rawIntervalExp (3^r) M a (t : ℤ)) / ((3^r : ℕ) : ℂ)

private lemma rawPrimitiveError_bound (r M : ℕ) (a : ℤ) (hr : 1 ≤ r) :
    ‖rawPrimitiveError r M a‖ ≤ p4BetaStar * p4AStar^r * rawLogFactor r := by
  let q := (3 : ℕ)^r
  let f := (range q).filter (fun t => ¬ 3 ∣ t)
  have hq : 0 < (q : ℝ) := by dsimp [q]; positivity
  have Hq : Odd q := (by decide : Odd (3 : ℕ)).pow
  have hmass : (∑ t ∈ f, rawFourierNorm M q t) ≤ (q : ℝ)*(1 + Real.log q) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold rawFourierNorm; exact norm_nonneg _))
      (raw_nonzero_mass M q Hq)
    intro t ht
    have H := mem_filter.mp ht
    exact mem_erase.mpr ⟨fun hz => H.2 (hz ▸ dvd_zero 3), H.1⟩
  have htbound (t : ℕ) (ht : t ∈ f) : ‖primitive r (t : ℤ)‖ ≤ p4BetaStar*p4AStar^r :=
    quartic_primitive_star r (t : ℤ) hr (by exact_mod_cast (mem_filter.mp ht).2)
  have E : Real.log (q : ℝ) = (r : ℝ)*Real.log 3 := by
    dsimp [q]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  unfold rawPrimitiveError
  change ‖(∑ t ∈ f, primitive r (t : ℤ) * rawIntervalExp q M a (t : ℤ)) / (q : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hq).2
  calc
    _ ≤ ∑ t ∈ f, ‖primitive r (t : ℤ) * rawIntervalExp q M a (t : ℤ)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ f, (p4BetaStar*p4AStar^r)*rawFourierNorm M q t := by
      refine sum_le_sum fun t ht => ?_
      rw [norm_mul, rawIntervalExp_norm]
      exact mul_le_mul_of_nonneg_right (htbound t ht) (norm_nonneg _)
    _ = (p4BetaStar*p4AStar^r) * ∑ t ∈ f, rawFourierNorm M q t := by rw [mul_sum]
    _ ≤ (p4BetaStar*p4AStar^r)*((q : ℝ)*(1 + Real.log q)) :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg p4BetaStar_nonneg (pow_nonneg p4AStar_nonneg _))
    _ = _ := by rw [rawLogFactor, E]; ring

/-- Integrating the low-frequency cancellation over an unsmoothed interval. -/
private lemma raw_first_hit_eq (k M : ℕ) (a : ℤ) :
    (∑ j ∈ range M, firstHitIndicator k (a + (j : ℤ))) =
      rawCleanTotal k M a / 3 - (rawPrimitiveError (k+1) M a).re := by
  let q := (3 : ℕ)^(k+1)
  let f := (range q).filter (fun t => ¬ 3 ∣ t)
  have hsum : (∑ j ∈ range M, (∑ t ∈ f,
      primitive (k+1) (t : ℤ) * cExp q (-(t : ℤ)*(a + (j : ℤ)))) / (q : ℂ)) =
        rawPrimitiveError (k+1) M a := by
    rw [← sum_div]
    change (∑ j ∈ range M, ∑ t ∈ f, primitive (k+1) (t : ℤ) *
        cExp q (-(t : ℤ)*(a + (j : ℤ)))) / (q : ℂ) =
      (∑ t ∈ f, primitive (k+1) (t : ℤ) * rawIntervalExp q M a (t : ℤ)) / (q : ℂ)
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [rawIntervalExp, mul_sum]
  have h : ((∑ j ∈ range M, firstHitIndicator k (a + (j : ℤ))) : ℂ) =
      (rawCleanTotal k M a : ℂ) / 3 - rawPrimitiveError (k+1) M a := by
    simp_rw [firstHit_fourier]
    rw [sum_sub_distrib, hsum, ← sum_div, ← Complex.ofReal_sum]
    rfl
  simpa only [← Complex.ofReal_sum, Complex.ofReal_re, Complex.sub_re, Complex.div_ofNat_re] using congrArg Complex.re h

private lemma raw_clean_succ (k M : ℕ) (a : ℤ) :
    rawCleanTotal (k+1) M a =
      (2/3 : ℝ)*rawCleanTotal k M a + (rawPrimitiveError (k+1) M a).re := by
  have h := raw_first_hit_eq k M a
  simp only [firstHitIndicator, sum_sub_distrib] at h
  change rawCleanTotal k M a - rawCleanTotal (k+1) M a = _ at h
  linarith only [h]

private lemma raw_clean_zero (M : ℕ) (a : ℤ) : rawCleanTotal 0 M a = M := by
  have hb : bad 0 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    decide
  simp [rawCleanTotal, clean4, hb]

private lemma raw_clean_error_le (k M : ℕ) (a : ℤ) :
    |rawCleanTotal k M a - (M : ℝ)*(2/3 : ℝ)^k| ≤ (120/100 : ℝ)*rawLogFactor k*p4AStar^k := by
  induction k with
  | zero =>
    rw [raw_clean_zero]
    norm_num [rawLogFactor]
  | succ k ih =>
    let e := rawPrimitiveError (k+1) M a
    have hgood : |e.re| ≤ p4BetaStar*p4AStar^(k+1)*rawLogFactor (k+1) :=
      (Complex.abs_re_le_norm e).trans (rawPrimitiveError_bound _ _ _ (by omega))
    have hg : (120/100 : ℝ)*rawLogFactor k*p4AStar^k ≤
        (120/100 : ℝ)*rawLogFactor (k+1)*p4AStar^k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rawLogFactor_succ k) (by norm_num))
        (pow_nonneg p4AStar_nonneg _)
    rw [raw_clean_succ]
    calc
      _ = |(2/3 : ℝ)*(rawCleanTotal k M a - (M : ℝ)*(2/3 : ℝ)^k) + e.re| := by
        congr 1
        rw [pow_succ]
        ring
      _ ≤ (2/3 : ℝ)*|rawCleanTotal k M a - (M : ℝ)*(2/3 : ℝ)^k| + |e.re| := by
        simpa only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)] using abs_add
          ((2/3 : ℝ)*(rawCleanTotal k M a - (M : ℝ)*(2/3 : ℝ)^k)) e.re
      _ ≤ (2/3 : ℝ)*((120/100 : ℝ)*rawLogFactor (k+1)*p4AStar^k) +
          p4BetaStar*p4AStar^(k+1)*rawLogFactor (k+1) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih.trans hg) (by norm_num)) hgood
      _ = ((2/3 : ℝ)*(120/100)+p4BetaStar*p4AStar) *
          (rawLogFactor (k+1)*p4AStar^k) := by rw [pow_succ]; ring
      _ ≤ ((120/100 : ℝ)*p4AStar) * (rawLogFactor (k+1)*p4AStar^k) :=
        mul_le_mul_of_nonneg_right raw_count_constant (mul_nonneg
          (rawLogFactor_nonneg (k+1)) (pow_nonneg p4AStar_nonneg _))
      _ = _ := by rw [pow_succ]; ring

private lemma raw_hit_error_le (k M : ℕ) (a : ℤ) :
    |(∑ j ∈ range M, firstHitIndicator k (a + (j : ℤ))) - (M : ℝ)*(2/3 : ℝ)^k/3| ≤
      (174/100 : ℝ)*rawLogFactor (k+1)*p4AStar^k := by
  let e := rawPrimitiveError (k+1) M a
  have hgood : |e.re| ≤ p4BetaStar*p4AStar^(k+1)*rawLogFactor (k+1) :=
    (Complex.abs_re_le_norm e).trans (rawPrimitiveError_bound _ _ _ (by omega))
  have hg : (120/100 : ℝ)*rawLogFactor k*p4AStar^k ≤
      (120/100 : ℝ)*rawLogFactor (k+1)*p4AStar^k :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rawLogFactor_succ k) (by norm_num))
      (pow_nonneg p4AStar_nonneg _)
  rw [raw_first_hit_eq]
  calc
    _ = |(rawCleanTotal k M a - (M : ℝ)*(2/3 : ℝ)^k)/3 - e.re| := by
      congr 1
      ring
    _ ≤ |rawCleanTotal k M a - (M : ℝ)*(2/3 : ℝ)^k|/3 + |e.re| := by
      simpa only [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] using
        abs_sub ((rawCleanTotal k M a - (M : ℝ)*(2/3 : ℝ)^k)/3) e.re
    _ ≤ (120/100 : ℝ)*rawLogFactor (k+1)*p4AStar^k/3 +
        p4BetaStar*p4AStar^(k+1)*rawLogFactor (k+1) :=
      add_le_add (div_le_div_of_nonneg_right ((raw_clean_error_le k M a).trans hg) (by norm_num)) hgood
    _ = ((120/100 : ℝ)/3+p4BetaStar*p4AStar) * (rawLogFactor (k+1)*p4AStar^k) := by
      rw [pow_succ]
      ring
    _ ≤ (174/100 : ℝ) * (rawLogFactor (k+1)*p4AStar^k) :=
      mul_le_mul_of_nonneg_right raw_hit_constant (mul_nonneg
        (rawLogFactor_nonneg (k+1)) (pow_nonneg p4AStar_nonneg _))
    _ = _ := by ring

/-- Equation (8) at the smaller quartic parameter. -/
theorem quartic_raw_count (k start N : ℕ) :
    |(unresolved k start N : ℝ) - (evenCount start N : ℝ)*(2/3 : ℝ)^k| ≤
      (120/100 : ℝ)*(1 + (k : ℝ)*Real.log 3)*p4AStar^k := by
  rw [unresolved_eq_even_sum]
  simpa only [rawCleanTotal, rawLogFactor, Nat.cast_add] using
    raw_clean_error_le k (evenCount start N) (evenStart start : ℤ)

/-- Equation (9) at the smaller quartic parameter. -/
theorem quartic_raw_hit (k start N : ℕ) :
    |(firstHitCount k start N : ℝ) - (evenCount start N : ℝ)*(2/3 : ℝ)^k/3| ≤
      (174/100 : ℝ)*(1 + ((k+1 : ℕ) : ℝ)*Real.log 3)*p4AStar^k := by
  rw [firstHitCount_eq_even_sum]
  simpa only [firstHitIndicator, rawLogFactor, Nat.cast_add] using
    raw_hit_error_le k (evenCount start N) (evenStart start : ℤ)

#print axioms quartic_raw_count
#print axioms quartic_raw_hit

end

end Erdos406
