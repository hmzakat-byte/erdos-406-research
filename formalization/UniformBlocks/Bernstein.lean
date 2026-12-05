import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# The quartic and quadratic cosine bounds

This file proves Lemma 2 of "Uniform blocks of exponents forcing a ternary
2 in powers of two". All terminating decimals denote exact rationals.
-/

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniformBlocks

def f2Raw (u : ℝ) : ℝ := 1 + (17 / 20) * u * (1 - u)

def f4Raw (u : ℝ) : ℝ :=
  1 + (8159 / 10000) * u - (6796 / 10000) * u^2
    - (2699 / 10000) * u^3 + (1321 / 10000) * u^4

def f_2 (x : ℝ) : ℝ := f2Raw (min x (1 - x))
def f_4 (x : ℝ) : ℝ := f4Raw (min x (1 - x))
def child (x : ℝ) (d : Fin 3) : ℝ := (x + (d.val : ℝ)) / 3

def bernsteinBasis (n k : ℕ) (x : ℝ) : ℝ :=
  (n.choose k : ℝ) * x^k * (1 - x)^(n - k)

def bernsteinCoeff (n : ℕ) (a : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), a i * (k.choose i : ℚ) / (n.choose i : ℚ)

def cosineTaylor (p : ℚ) (m : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (-1 : ℝ)^j * ((p : ℝ) * y)^(2 * j) / ((2 * j).factorial : ℝ)

def foldedChild (z : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then z / 6 else if i = 1 then 1 / 3 + z / 6 else 1 / 3 - z / 6

def residual (F : ℝ → ℝ) (rho : ℝ) (p : ℚ) (m : ℕ)
    (z : ℝ) (i j : Fin 3) : ℝ :=
  2 * rho * F (z / 2)
    - cosineTaylor p m (foldedChild z i) * F (foldedChild z i)
    - cosineTaylor p m (foldedChild z j) * F (foldedChild z j)

def quadMargin (i j : Fin 3) : ℝ :=
  if i.val + j.val = 1 then 0.005523241728
  else if i.val + j.val = 2 then 0.003453706061
  else 0.411046483457

def quarticMargin (i j : Fin 3) : ℝ :=
  if i.val + j.val = 1 then 0.000054028138
  else if i.val + j.val = 2 then 0.000051590939
  else 0.406008056277

def WeightedCosine (f : ℝ → ℝ) (rho : ℝ) : Prop :=
  (∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ i j : Fin 3, i ≠ j →
    |Real.cos (Real.pi * child x i)| * f (child x i) +
    |Real.cos (Real.pi * child x j)| * f (child x j) ≤ 2 * rho * f x) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ f x ∧ f x < 3 / 2) ∧
  f (1 / 3) / (2 * rho) < 746 / 1000

private theorem bernstein_monomial (n i : ℕ) (hi : i ≤ n) (x : ℝ) :
    (∑ k ∈ Finset.range (n+1),
      (k.choose i : ℝ) / (n.choose i : ℝ) * bernsteinBasis n k x) = x^i := by
  let F : ℕ → ℝ := fun k =>
    (k.choose i : ℝ) / (n.choose i : ℝ) * bernsteinBasis n k x
  change (∑ k ∈ Finset.range (n+1), F k) = x^i
  have hsplit : n+1 = i+(n-i+1) := by omega
  have hzero : (∑ k ∈ Finset.range i, F k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp [F, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  have hn : (n.choose i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hi).ne'
  calc
    (∑ k ∈ Finset.range (n+1), F k) =
        (∑ k ∈ Finset.range i, F k) +
          ∑ j ∈ Finset.range (n-i+1), F (i+j) := by
      conv_lhs => rw [hsplit, Finset.sum_range_add]
    _ = x^i * ∑ j ∈ Finset.range (n-i+1),
        x^j * (1-x)^(n-i-j) * ((n-i).choose j : ℝ) := by
      rw [hzero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hij : i+j ≤ n := by omega
      have hcN := Nat.choose_mul hij (show i ≤ i+j by omega)
      rw [show i+j-i = j by omega] at hcN
      have hc : (n.choose (i+j) : ℝ) * ((i+j).choose i : ℝ) =
          (n.choose i : ℝ) * ((n-i).choose j : ℝ) := by exact_mod_cast hcN
      have hdiv : ((i+j).choose i : ℝ) / (n.choose i : ℝ) *
          (n.choose (i+j) : ℝ) = ((n-i).choose j : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_iff hn]
        simpa [mul_comm] using hc
      calc
        F (i+j) = (((i+j).choose i : ℝ) / (n.choose i : ℝ) *
          (n.choose (i+j) : ℝ)) * x^(i+j) * (1-x)^(n-(i+j)) := by
          dsimp [F, bernsteinBasis]
          ring
        _ = _ := by
          rw [hdiv, show n-(i+j) = n-i-j by omega, pow_add]
          ring
    _ = x^i := by rw [← add_pow, show x+(1-x) = 1 by ring, one_pow, mul_one]

/-- Convert monomial coefficients to Bernstein coefficients of the same degree. -/
theorem bernstein_basis_identity (n : ℕ) (a : ℕ → ℚ) (x : ℝ) :
    (∑ i ∈ Finset.range (n+1), (a i : ℝ)*x^i) =
    ∑ k ∈ Finset.range (n+1), (bernsteinCoeff n a k : ℝ)*bernsteinBasis n k x := by
  symm
  simp only [bernsteinCoeff, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Finset.sum_mul]
  calc
    _ = ∑ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1),
        (a i : ℝ) * (k.choose i : ℝ) / (n.choose i : ℝ) * bernsteinBasis n k x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      apply Finset.sum_subset
      · intro i hi
        have hk' := Finset.mem_range.mp hk
        have hi' := Finset.mem_range.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i _ hi
        rw [Finset.mem_range] at hi
        simp [Nat.choose_eq_zero_of_lt (show k < i by omega)]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi' => ?_
      have hi : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
      rw [← bernstein_monomial n i hi x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

/-- Nonnegative Bernstein coefficients certify nonnegative values on the unit interval. -/
theorem bernstein_nonnegative (n : ℕ) (a : ℕ → ℚ) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : ∀ k ≤ n, 0 ≤ bernsteinCoeff n a k) :
    0 ≤ ∑ i ∈ Finset.range (n+1), (a i : ℝ)*x^i := by
  rw [bernstein_basis_identity]
  refine Finset.sum_nonneg fun k hk => ?_
  have h₀ : 0 ≤ x := hx.1
  have h₁ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hb : (0 : ℝ) ≤ (bernsteinCoeff n a k : ℝ) := by
    exact_mod_cast ha k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  unfold bernsteinBasis
  positivity

private theorem cosine_partial_antitone {z : ℝ} (hz : 0 ≤ z) (hz₂ : z ≤ 2) :
    Antitone (fun k : ℕ =>
      ∑ j ∈ Finset.range (2*k+1), (-1:ℝ)^j * (z^(2*j) / ((2*j).factorial : ℝ))) := by
  let c (j : ℕ) := z^(2*j) / ((2*j).factorial : ℝ)
  have hsq : z^2 ≤ 4 := by
    simpa only [pow_two, show (2:ℝ)*2 = 4 by norm_num] using
      mul_le_mul hz₂ hz₂ hz (by norm_num : (0:ℝ) ≤ 2)
  have hc (j : ℕ) (hj : 1 ≤ j) : c (j+1) ≤ c j := by
    let a : ℝ := ((2*j+1 : ℕ) : ℝ)
    let b : ℝ := ((2*j+1+1 : ℕ) : ℝ)
    have ha : 1 ≤ a := by
      dsimp [a]
      exact_mod_cast (show 1 ≤ 2*j+1 by omega)
    have hb : 4 ≤ b := by
      dsimp [b]
      exact_mod_cast (show 4 ≤ 2*j+1+1 by omega)
    have hb₀ : 0 ≤ b := by linarith
    have hab : 0 < a*b := mul_pos (by linarith) (by linarith)
    have hprod : z^2 ≤ a*b :=
      (hsq.trans hb).trans (by simpa using mul_le_mul_of_nonneg_right ha hb₀)
    have hfactor : c (j+1) = c j * (z^2 / (a*b)) := by
      dsimp only [c, a, b]
      rw [show 2*(j+1) = 2*j+1+1 by omega, Nat.factorial_succ (2*j+1),
        Nat.factorial_succ (2*j), pow_succ z (2*j+1), pow_succ z (2*j), div_mul_div_comm]
      push_cast
      congr 1 <;> ring
    rw [hfactor]
    exact mul_le_of_le_one_right (by dsimp only [c]; positivity)
      ((div_le_one hab).2 hprod)
  change Antitone (fun k : ℕ => ∑ j ∈ Finset.range (2*k+1), (-1:ℝ)^j * c j)
  refine antitone_nat_of_succ_le fun k => ?_
  dsimp only
  rw [show 2*(k+1)+1 = (2*k+1+1)+1 by omega, Finset.sum_range_succ _ (2*k+1+1),
    Finset.sum_range_succ _ (2*k+1)]
  have hneg : (-1:ℝ)^(2*k+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have hpos : (-1:ℝ)^(2*k+1+1) = 1 := by rw [pow_succ, hneg]; norm_num
  rw [hneg, hpos, neg_one_mul, one_mul]
  linarith only [hc (2*k+1) (by omega)]

/-- The alternating cosine upper truncation at a rational lower bound on `π`. -/
theorem cosine_le_taylor (p : ℚ) (m : ℕ) (hp : 0 ≤ p) (hpi : (p:ℝ) < Real.pi)
    (hm : Even m) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    Real.cos (Real.pi*y) ≤ cosineTaylor p m y := by
  let z : ℝ := (p:ℝ)*y
  have hp₀ : (0:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hz : 0 ≤ z := mul_nonneg hp₀ hy.1
  have hcos : Real.cos (Real.pi*y) ≤ Real.cos z :=
    Real.cos_le_cos_of_nonneg_of_le_pi hz
      (mul_le_of_le_one_right Real.pi_pos.le (by linarith [hy.2]))
      (mul_le_mul_of_nonneg_right hpi.le hy.1)
  refine hcos.trans ?_
  have hz₂ : z ≤ 2 := by
    calc
      z ≤ Real.pi * (1/2) := mul_le_mul hpi.le hy.2 hy.1 Real.pi_pos.le
      _ ≤ 2 := by linarith [Real.pi_lt_d4]
  let S (k : ℕ) := ∑ j ∈ Finset.range (2*k+1),
    (-1:ℝ)^j * (z^(2*j) / ((2*j).factorial : ℝ))
  have hsub : Filter.Tendsto (fun k : ℕ => 2*k+1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun k : ℕ => by dsimp; omega) Filter.tendsto_id
  have hlim : Filter.Tendsto S Filter.atTop (nhds (Real.cos z)) := by
    simpa [S, mul_div_assoc, Function.comp_def] using (Real.hasSum_cos z).tendsto_sum_nat.comp hsub
  obtain ⟨k, hk⟩ := hm
  have hk' : m = 2*k := by omega
  have hfinal := (cosine_partial_antitone hz hz₂).le_of_tendsto hlim k
  rw [hk']
  simpa [cosineTaylor, z, mul_div_assoc] using hfinal

/-- Monomial coefficients of the residual minus its stated lower bound. -/
private def quad01Coeffs (i : ℕ) : ℚ :=
  ([4375720584998015310148213 / 6094990540800000000000000000000000000,
      3670209422583357006911941310133594473 / 3482851737600000000000000000000000000,
      -50015457891178689397815937620669377 / 773967052800000000000000000000000000,
      -103122197007478716878741075302633507 / 8126654054400000000000000000000000000,
      -3144054959549513394088708100519543 / 290237644800000000000000000000000000,
      944598105241986114600128315330623 / 3095868211200000000000000000000000000,
      3125643045962991177337177862600983 / 18575209267200000000000000000000000000,
      -601525498944276688960542690978823 / 130026464870400000000000000000000000000,
      -241546097855621563665083343154723 / 173368619827200000000000000000000000000,
      41284345042988363846391883210097 / 1560317578444800000000000000000000000000,
      41284345042988363846391883210097 / 6241270313779200000000000000000000000000] : List ℚ).getD i 0

private theorem quad01Nonneg (k : ℕ) (hk : k ≤ 10) :
    0 ≤ bernsteinCoeff 10 quad01Coeffs k := by
  interval_cases k <;>
    norm_num [bernsteinCoeff, quad01Coeffs, List.getD, Finset.sum_range_succ, Nat.choose]

private theorem quad01Bound (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    quadMargin 0 1 ≤ residual f2Raw (4 / 5) (31415 / 10000) 4 z 0 1 := by
  have h := bernstein_nonnegative 10 quad01Coeffs z hz quad01Nonneg
  have he : (∑ k ∈ Finset.range (10 + 1), (quad01Coeffs k : ℝ) * z^k)
      = residual f2Raw (4 / 5) (31415 / 10000) 4 z 0 1 - quadMargin 0 1 := by
    simp only [residual, foldedChild,
      if_pos (rfl : (0 : Fin 3) = 0), if_pos (rfl : (1 : Fin 3) = 1),
      if_neg (show (1 : Fin 3) ≠ 0 by decide),
      if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    norm_num [quad01Coeffs, List.getD, Finset.sum_range_succ, f2Raw,
      cosineTaylor, quadMargin, Fin.isValue]
    ring
  rw [he] at h
  exact sub_nonneg.mp h


/-- Monomial coefficients of the residual minus its stated lower bound. -/
private def quad02Coeffs (i : ℕ) : ℚ :=
  ([12613800318588939298598015310148213 / 6094990540800000000000000000000000000,
      79660948232642993088058689866405527 / 3482851737600000000000000000000000000,
      -50015457891178689397815937620669377 / 773967052800000000000000000000000000,
      418732429548160956878741075302633507 / 8126654054400000000000000000000000000,
      -3144054959549513394088708100519543 / 290237644800000000000000000000000000,
      -3691303931760211032360128315330623 / 3095868211200000000000000000000000000,
      3125643045962991177337177862600983 / 18575209267200000000000000000000000000,
      1655698312348671201222459474978823 / 130026464870400000000000000000000000000,
      -241546097855621563665083343154723 / 173368619827200000000000000000000000000,
      -41284345042988363846391883210097 / 624127031377920000000000000000000000000,
      41284345042988363846391883210097 / 6241270313779200000000000000000000000000] : List ℚ).getD i 0

private theorem quad02Nonneg (k : ℕ) (hk : k ≤ 10) :
    0 ≤ bernsteinCoeff 10 quad02Coeffs k := by
  interval_cases k <;>
    norm_num [bernsteinCoeff, quad02Coeffs, List.getD, Finset.sum_range_succ, Nat.choose]

private theorem quad02Bound (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    quadMargin 0 2 ≤ residual f2Raw (4 / 5) (31415 / 10000) 4 z 0 2 := by
  have h := bernstein_nonnegative 10 quad02Coeffs z hz quad02Nonneg
  have he : (∑ k ∈ Finset.range (10 + 1), (quad02Coeffs k : ℝ) * z^k)
      = residual f2Raw (4 / 5) (31415 / 10000) 4 z 0 2 - quadMargin 0 2 := by
    simp only [residual, foldedChild,
      if_pos (rfl : (0 : Fin 3) = 0), if_pos (rfl : (1 : Fin 3) = 1),
      if_neg (show (1 : Fin 3) ≠ 0 by decide),
      if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    norm_num [quad02Coeffs, List.getD, Finset.sum_range_succ, f2Raw,
      cosineTaylor, quadMargin, Fin.isValue]
    ring
  rw [he] at h
  exact sub_nonneg.mp h


/-- Monomial coefficients of the residual minus its stated lower bound. -/
private def quad12Coeffs (i : ℕ) : ℚ :=
  ([1328225314598015310148213 / 3047495270400000000000000000000000000,
      17 / 25,
      -42802754118097089397815937620669377 / 386983526400000000000000000000000000,
      0,
      -1295902304558084266888708100519543 / 145118822400000000000000000000000000,
      0,
      1220774428466368880341925702600983 / 9287604633600000000000000000000000000,
      0,
      -14304410915188085701335104281759 / 12383472844800000000000000000000000000,
      0,
      41284345042988363846391883210097 / 6241270313779200000000000000000000000000] : List ℚ).getD i 0

private theorem quad12Nonneg (k : ℕ) (hk : k ≤ 10) :
    0 ≤ bernsteinCoeff 10 quad12Coeffs k := by
  interval_cases k <;>
    norm_num [bernsteinCoeff, quad12Coeffs, List.getD, Finset.sum_range_succ, Nat.choose]

private theorem quad12Bound (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    quadMargin 1 2 ≤ residual f2Raw (4 / 5) (31415 / 10000) 4 z 1 2 := by
  have h := bernstein_nonnegative 10 quad12Coeffs z hz quad12Nonneg
  have he : (∑ k ∈ Finset.range (10 + 1), (quad12Coeffs k : ℝ) * z^k)
      = residual f2Raw (4 / 5) (31415 / 10000) 4 z 1 2 - quadMargin 1 2 := by
    simp only [residual, foldedChild,
      if_pos (rfl : (0 : Fin 3) = 0), if_pos (rfl : (1 : Fin 3) = 1),
      if_neg (show (1 : Fin 3) ≠ 0 by decide),
      if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    norm_num [quad12Coeffs, List.getD, Finset.sum_range_succ, f2Raw,
      cosineTaylor, quadMargin, Fin.isValue]
    ring
  rw [he] at h
  exact sub_nonneg.mp h


private theorem residual_swap (F : ℝ → ℝ) (rho : ℝ) (p : ℚ) (m : ℕ)
    (z : ℝ) (i j : Fin 3) :
    residual F rho p m z i j = residual F rho p m z j i := by
  unfold residual
  ring


private theorem quadMargin_swap (i j : Fin 3) : quadMargin i j = quadMargin j i := by
  unfold quadMargin
  rw [add_comm i.val j.val]

theorem quadratic_certificate (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (i j : Fin 3) (hij : i ≠ j) :
    quadMargin i j ≤ residual f2Raw (4 / 5) (31415 / 10000) 4 z i j := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact quad01Bound z hz
  · exact quad02Bound z hz
  · rw [quadMargin_swap, residual_swap]
    exact quad01Bound z hz
  · exact False.elim (hij rfl)
  · exact quad12Bound z hz
  · rw [quadMargin_swap, residual_swap]
    exact quad02Bound z hz
  · rw [quadMargin_swap, residual_swap]
    exact quad12Bound z hz
  · exact False.elim (hij rfl)

private def bbFold (x : ℝ) : ℝ := min x (1 - x)

private theorem bbFold_bounds (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    bbFold x ∈ Set.Icc (0:ℝ) (1/2) := by
  constructor
  · exact le_min hx.1 (sub_nonneg.mpr hx.2)
  · by_cases h : x ≤ 1/2
    · exact (min_le_left x (1-x)).trans h
    · have h' := min_le_right x (1-x)
      change min x (1-x) ≤ (1/2 : ℝ)
      linarith

private theorem bbFold_reflect (x : ℝ) : bbFold (1-x) = bbFold x := by
  unfold bbFold
  rw [show (1:ℝ) - (1-x) = x by ring, min_comm]

private theorem bbCos_reflect (x : ℝ) :
    |Real.cos (Real.pi*(1-x))| = |Real.cos (Real.pi*x)| := by
  rw [show Real.pi*(1-x) = Real.pi - Real.pi*x by ring, Real.cos_pi_sub, abs_neg]

private theorem bbCos_fold (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |Real.cos (Real.pi*x)| = Real.cos (Real.pi*bbFold x) := by
  have cos_nonneg (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
      0 ≤ Real.cos (Real.pi*u) := by
    have hLo := mul_nonneg Real.pi_pos.le hu.1
    have hHi := mul_le_mul_of_nonneg_left hu.2 Real.pi_pos.le
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) (by linarith)
  have hlo := hx.1
  have hhi := hx.2
  by_cases h : x ≤ 1/2
  · have e : bbFold x = x := min_eq_left (by linarith)
    rw [e, abs_of_nonneg (cos_nonneg x ⟨hlo, h⟩)]
  · have e : bbFold x = 1-x := min_eq_right (by linarith)
    rw [e, ← bbCos_reflect x]
    exact abs_of_nonneg (cos_nonneg (1-x) ⟨by linarith, by linarith⟩)

private theorem bbChild_mem (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (i : Fin 3) :
    child x i ∈ Set.Icc (0:ℝ) 1 := by
  have hlo := hx.1
  have hhi := hx.2
  have hi : (i.val : ℝ) ≤ 2 := by
    exact_mod_cast (show i.val ≤ 2 by have ht := i.isLt; omega)
  have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  unfold child
  constructor <;> linarith

private theorem bbChild_reflect (x : ℝ) (i : Fin 3) :
    child (1-x) i.rev = 1-child x i := by
  fin_cases i <;> norm_num [child, Fin.rev] <;> ring

private theorem bbChild_fold (x : ℝ) (hx : 0 ≤ x) (hhalf : x ≤ 1/2) (i : Fin 3) :
    bbFold (child x i) = foldedChild (2*x) i := by
  fin_cases i
  · norm_num [bbFold, child, foldedChild]
    rw [min_eq_left (by linarith)]
    ring
  · norm_num [bbFold, child, foldedChild]
    rw [min_eq_left (by linarith)]
    ring
  · norm_num [bbFold, child, foldedChild]
    rw [min_eq_right (by linarith)]
    ring

private theorem bbF2Raw_bounds (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    1 ≤ f2Raw u ∧ f2Raw u < 3/2 := by
  have h0 := hu.1
  have h1 := hu.2
  have hL : 0 ≤ u*(1-u) := mul_nonneg h0 (by linarith)
  have hU : u*(1-u) ≤ (1/2:ℝ)*1 :=
    mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
  unfold f2Raw
  constructor
  · nlinarith only [hL]
  · nlinarith only [hU]

private theorem bbF4Raw_bounds (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    1 ≤ f4Raw u ∧ f4Raw u < 3/2 := by
  have h0 := hu.1
  have h1 := hu.2
  have h2 : u^2 ≤ (1/4:ℝ) := by
    have h := mul_le_mul h1 h1 h0 (by norm_num : (0:ℝ) ≤ 1/2)
    nlinarith only [h]
  have h3 : 0 ≤ u^3 := pow_nonneg h0 _
  have h4 : u^4 ≤ (1/16:ℝ) := by
    have h := mul_le_mul h2 h2 (sq_nonneg u) (by norm_num : (0:ℝ) ≤ 1/4)
    nlinarith only [h]
  have hcoef :
      0 ≤ (8159/10000:ℝ) - (6796/10000:ℝ)*u -
        (2699/10000:ℝ)*u^2 + (1321/10000:ℝ)*u^3 := by
    linarith only [h1, h2, h3]
  have hprod := mul_nonneg h0 hcoef
  unfold f4Raw
  constructor
  · nlinarith only [hprod]
  · linarith only [h1, sq_nonneg u, h3, h4]

private theorem bbBound_from_residual (F : ℝ → ℝ) (ρ δ : ℝ) (p : ℚ) (m : ℕ)
    (hF : ∀ u ∈ Set.Icc (0:ℝ) (1/2), 0 ≤ F u)
    (hT : ∀ u ∈ Set.Icc (0:ℝ) (1/2), Real.cos (Real.pi*u) ≤ cosineTaylor p m u)
    (hres : ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ i j : Fin 3, i ≠ j →
      δ ≤ residual F ρ p m z i j) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ i j : Fin 3, i ≠ j →
      |Real.cos (Real.pi*child x i)| * F (bbFold (child x i)) +
      |Real.cos (Real.pi*child x j)| * F (bbFold (child x j)) + δ ≤
      2*ρ*F (bbFold x) := by
  have half (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1/2) (a b : Fin 3) (hab : a ≠ b) :
      |Real.cos (Real.pi*child y a)| * F (bbFold (child y a)) +
      |Real.cos (Real.pi*child y b)| * F (bbFold (child y b)) + δ ≤
      2*ρ*F (bbFold y) := by
    have hy : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy0, by linarith⟩
    have hz : 2*y ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have fact (d : Fin 3) :
        |Real.cos (Real.pi*child y d)| * F (bbFold (child y d)) ≤
        cosineTaylor p m (foldedChild (2*y) d) * F (foldedChild (2*y) d) := by
      have r := bbFold_bounds _ (bbChild_mem y hy d)
      rw [bbChild_fold y hy0 hy1 d] at r
      rw [bbCos_fold _ (bbChild_mem y hy d), bbChild_fold y hy0 hy1 d]
      exact mul_le_mul_of_nonneg_right (hT _ r) (hF _ r)
    have h := hres (2*y) hz a b hab
    unfold residual at h
    rw [show 2*y/2 = y by ring] at h
    rw [show bbFold y = y from min_eq_left (by linarith)]
    linarith only [h, fact a, fact b]
  intro x hx i j hij
  by_cases h : x ≤ 1/2
  · exact half x hx.1 h i j hij
  · have r := half (1-x) (by linarith [hx.2]) (by linarith)
      i.rev j.rev (fun e => hij (Fin.rev_injective e))
    rw [bbChild_reflect x i, bbChild_reflect x j, bbCos_reflect, bbCos_reflect,
      bbFold_reflect, bbFold_reflect, bbFold_reflect] at r
    exact r

/-- Lemma 2 for the quadratic weight. -/
theorem weightedCosine_f2 : WeightedCosine f_2 (4/5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx i j hij
    have hp : ((31415/10000 : ℚ) : ℝ) < Real.pi := by
      calc
        _ = (3.1415 : ℝ) := by norm_num
        _ < Real.pi := Real.pi_gt_d4
    have h := bbBound_from_residual f2Raw (4/5) 0 (31415/10000) 4
      (fun u hu => zero_le_one.trans (bbF2Raw_bounds u hu).1)
      (fun _ hu => cosine_le_taylor (31415/10000) 4 (by norm_num) hp ⟨2,rfl⟩ hu)
      (fun z hz a b hab => (show (0:ℝ) ≤ quadMargin a b by
        unfold quadMargin
        split_ifs <;> norm_num).trans (quadratic_certificate z hz a b hab))
      x hx i j hij
    simpa only [add_zero] using h
  · intro x hx
    exact bbF2Raw_bounds _ (bbFold_bounds x hx)
  · norm_num [f_2, f2Raw, min_def]

/-- Monomial coefficients of the residual minus its stated lower bound. -/
private def quartic01Coeffs (i : ℕ) : ℚ :=
  ([22469880685882689191021410172540554753163199506824778177967501935801 / 29456354619648000000000000000000000000000000000000000000000000000000000000000000,
      212111958509339166647649803782474860168107730990236475388331943881132433591977443 / 206194482337536000000000000000000000000000000000000000000000000000000000000000000,
      33731027577515806444767032385420578335389751737272909450263084048046552779969 / 54985195290009600000000000000000000000000000000000000000000000000000000000000000,
      -108541303547233693720650995654610151424130928332273443104168404401282922222323087 / 1649555858700288000000000000000000000000000000000000000000000000000000000000000000,
      4258892979513491928805963419324962070995998864250209642870086507663636030450287 / 1649555858700288000000000000000000000000000000000000000000000000000000000000000000,
      121119350129253016387452546779948845534687428947051244801204956927413473049 / 687314941125120000000000000000000000000000000000000000000000000000000000000000,
      223143627768000748090455740105725797321566040786570970477397633786366005650991 / 1199676988145664000000000000000000000000000000000000000000000000000000000000000000,
      -132251705880875318281673249534263575455716519438781047326927098881899953041 / 68552970751180800000000000000000000000000000000000000000000000000000000000000000,
      -479547747208985876402966406016965927292621049200681520910218231835735963803 / 266594886254592000000000000000000000000000000000000000000000000000000000000000000,
      82351280136974558241235257298522833477625210861665411183218844560979285869 / 4798707952582656000000000000000000000000000000000000000000000000000000000000000000,
      201617428252389213316241976936914612313227607556161331600885967355323075419 / 19194831810330624000000000000000000000000000000000000000000000000000000000000000000,
      -15230271581104732356885745353171133590227315037810535173641106561545344987 / 140762099942424576000000000000000000000000000000000000000000000000000000000000000000,
      -308053940650722466295340838292528687146830689636471467170383053275809887 / 7677932724132249600000000000000000000000000000000000000000000000000000000000000000,
      148433440078742774038902157927451019264431369138709516920915959651392587 / 337829039861818982400000000000000000000000000000000000000000000000000000000000000000,
      17749306368572821233725465262490788164839349789879680646050869468716243 / 160870971362770944000000000000000000000000000000000000000000000000000000000000000000,
      -326263714061557561585274664582648630371305861740307035223550033327393 / 482612914088312832000000000000000000000000000000000000000000000000000000000000000000,
      -1220947213244525605819115671143566121021232417447437942012208481658601 / 6756580797236379648000000000000000000000000000000000000000000000000000000000000000000] : List ℚ).getD i 0

set_option maxHeartbeats 3000000 in
private theorem quartic01Nonneg (k : ℕ) (hk : k ≤ 16) :
    0 ≤ bernsteinCoeff 16 quartic01Coeffs k := by
  interval_cases k <;>
    norm_num [bernsteinCoeff, quartic01Coeffs, List.getD, Finset.sum_range_succ, Nat.choose]

private theorem quartic01Bound (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    quarticMargin 0 1 ≤ residual f4Raw (79705 / 100000) (314159 / 100000) 6 z 0 1 := by
  have h := bernstein_nonnegative 16 quartic01Coeffs z hz quartic01Nonneg
  have he : (∑ k ∈ Finset.range (16 + 1), (quartic01Coeffs k : ℝ) * z^k)
      = residual f4Raw (79705 / 100000) (314159 / 100000) 6 z 0 1 - quarticMargin 0 1 := by
    simp only [residual, foldedChild,
      if_pos (rfl : (0 : Fin 3) = 0), if_pos (rfl : (1 : Fin 3) = 1),
      if_neg (show (1 : Fin 3) ≠ 0 by decide),
      if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    norm_num [quartic01Coeffs, List.getD, Finset.sum_range_succ, f4Raw,
      cosineTaylor, quarticMargin, Fin.isValue]
    ring
  rw [he] at h
  exact sub_nonneg.mp h


/-- Monomial coefficients of the residual minus its stated lower bound. -/
private def quartic02Coeffs (i : ℕ) : ℚ :=
  ([71791020492532171834689191021410172540554753163199506824778177967501935801 / 29456354619648000000000000000000000000000000000000000000000000000000000000000000,
      -8040594045965779809803782474860168107730990236475388331943881132433591977443 / 206194482337536000000000000000000000000000000000000000000000000000000000000000000,
      33731027577515806444767032385420578335389751737272909450263084048046552779969 / 54985195290009600000000000000000000000000000000000000000000000000000000000000000,
      -3269359290639925457892653625389848575869071667726556895831595598717077777676913 / 1649555858700288000000000000000000000000000000000000000000000000000000000000000000,
      4258892979513491928805963419324962070995998864250209642870086507663636030450287 / 1649555858700288000000000000000000000000000000000000000000000000000000000000000000,
      -941971540792019247926695504902064585534687428947051244801204956927413473049 / 687314941125120000000000000000000000000000000000000000000000000000000000000000,
      223143627768000748090455740105725797321566040786570970477397633786366005650991 / 1199676988145664000000000000000000000000000000000000000000000000000000000000000000,
      1202352605209147524645690234372992187169365031438781047326927098881899953041 / 68552970751180800000000000000000000000000000000000000000000000000000000000000000,
      -479547747208985876402966406016965927292621049200681520910218231835735963803 / 266594886254592000000000000000000000000000000000000000000000000000000000000000000,
      -86916594269480491971358371509181306995344054415317407883316977794425612267 / 685529707511808000000000000000000000000000000000000000000000000000000000000000000,
      201617428252389213316241976936914612313227607556161331600885967355323075419 / 19194831810330624000000000000000000000000000000000000000000000000000000000000000000,
      80855874242423858992930738213747975505512331935980548992588451121545344987 / 140762099942424576000000000000000000000000000000000000000000000000000000000000000000,
      -308053940650722466295340838292528687146830689636471467170383053275809887 / 7677932724132249600000000000000000000000000000000000000000000000000000000000000000,
      -421573322269810270140999397358049196302475642285370811247556598109385143 / 241306457044156416000000000000000000000000000000000000000000000000000000000000000000,
      17749306368572821233725465262490788164839349789879680646050869468716243 / 160870971362770944000000000000000000000000000000000000000000000000000000000000000000,
      1220947213244525605819115671143566121021232417447437942012208481658601 / 422286299827273728000000000000000000000000000000000000000000000000000000000000000000,
      -1220947213244525605819115671143566121021232417447437942012208481658601 / 6756580797236379648000000000000000000000000000000000000000000000000000000000000000000] : List ℚ).getD i 0

set_option maxHeartbeats 3000000 in
private theorem quartic02Nonneg (k : ℕ) (hk : k ≤ 16) :
    0 ≤ bernsteinCoeff 16 quartic02Coeffs k := by
  interval_cases k <;>
    norm_num [bernsteinCoeff, quartic02Coeffs, List.getD, Finset.sum_range_succ, Nat.choose]

private theorem quartic02Bound (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    quarticMargin 0 2 ≤ residual f4Raw (79705 / 100000) (314159 / 100000) 6 z 0 2 := by
  have h := bernstein_nonnegative 16 quartic02Coeffs z hz quartic02Nonneg
  have he : (∑ k ∈ Finset.range (16 + 1), (quartic02Coeffs k : ℝ) * z^k)
      = residual f4Raw (79705 / 100000) (314159 / 100000) 6 z 0 2 - quarticMargin 0 2 := by
    simp only [residual, foldedChild,
      if_pos (rfl : (0 : Fin 3) = 0), if_pos (rfl : (1 : Fin 3) = 1),
      if_neg (show (1 : Fin 3) ≠ 0 by decide),
      if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    norm_num [quartic02Coeffs, List.getD, Finset.sum_range_succ, f4Raw,
      cosineTaylor, quarticMargin, Fin.isValue]
    ring
  rw [he] at h
  exact sub_nonneg.mp h


/-- Monomial coefficients of the residual minus its stated lower bound. -/
private def quartic12Coeffs (i : ℕ) : ℚ :=
  ([7741703376058689191021410172540554753163199506824778177967501935801 / 14728177309824000000000000000000000000000000000000000000000000000000000000000000,
      130062619 / 200000000,
      -1095477390349176914945312967614579421664610248262727090549736915951953447220031 / 27492597645004800000000000000000000000000000000000000000000000000000000000000000,
      -43024759 / 800000000,
      3006413750330979783452708282978882070995998864250209642870086507663636030450287 / 824777929350144000000000000000000000000000000000000000000000000000000000000000000,
      0,
      101123145423746303991261240926609225514522840786570970477397633786366005650991 / 599838494072832000000000000000000000000000000000000000000000000000000000000000000,
      0,
      -213062843886247650506902632007166562301189552883821520910218231835735963803 / 133297443127296000000000000000000000000000000000000000000000000000000000000000000,
      0,
      86662222060300669062229789445249156134576525000325871398091167355323075419 / 9597415905165312000000000000000000000000000000000000000000000000000000000000000000,
      0,
      -1427113585218865035969931108809406475809552588909118156760943187179747757 / 42228629982727372800000000000000000000000000000000000000000000000000000000000000000,
      0,
      8058993899132516712899545969788772506491410240589072734966559651039639 / 80435485681385472000000000000000000000000000000000000000000000000000000000000000000,
      0,
      -1220947213244525605819115671143566121021232417447437942012208481658601 / 6756580797236379648000000000000000000000000000000000000000000000000000000000000000000] : List ℚ).getD i 0

set_option maxHeartbeats 3000000 in
private theorem quartic12Nonneg (k : ℕ) (hk : k ≤ 16) :
    0 ≤ bernsteinCoeff 16 quartic12Coeffs k := by
  interval_cases k <;>
    norm_num [bernsteinCoeff, quartic12Coeffs, List.getD, Finset.sum_range_succ, Nat.choose]

private theorem quartic12Bound (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    quarticMargin 1 2 ≤ residual f4Raw (79705 / 100000) (314159 / 100000) 6 z 1 2 := by
  have h := bernstein_nonnegative 16 quartic12Coeffs z hz quartic12Nonneg
  have he : (∑ k ∈ Finset.range (16 + 1), (quartic12Coeffs k : ℝ) * z^k)
      = residual f4Raw (79705 / 100000) (314159 / 100000) 6 z 1 2 - quarticMargin 1 2 := by
    simp only [residual, foldedChild,
      if_pos (rfl : (0 : Fin 3) = 0), if_pos (rfl : (1 : Fin 3) = 1),
      if_neg (show (1 : Fin 3) ≠ 0 by decide),
      if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    norm_num [quartic12Coeffs, List.getD, Finset.sum_range_succ, f4Raw,
      cosineTaylor, quarticMargin, Fin.isValue]
    ring
  rw [he] at h
  exact sub_nonneg.mp h


private theorem quarticMargin_swap (i j : Fin 3) : quarticMargin i j = quarticMargin j i := by
  unfold quarticMargin
  rw [add_comm i.val j.val]

theorem quartic_certificate (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (i j : Fin 3) (hij : i ≠ j) :
    quarticMargin i j ≤ residual f4Raw (79705 / 100000) (314159 / 100000) 6 z i j := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact quartic01Bound z hz
  · exact quartic02Bound z hz
  · rw [quarticMargin_swap, residual_swap]
    exact quartic01Bound z hz
  · exact False.elim (hij rfl)
  · exact quartic12Bound z hz
  · rw [quarticMargin_swap, residual_swap]
    exact quartic02Bound z hz
  · rw [quarticMargin_swap, residual_swap]
    exact quartic12Bound z hz
  · exact False.elim (hij rfl)

private theorem bbWeighted4_margin (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (i j : Fin 3) (hij : i ≠ j) :
    |Real.cos (Real.pi*child x i)| * f_4 (child x i) +
    |Real.cos (Real.pi*child x j)| * f_4 (child x j) + (1/20000:ℝ) ≤
    2*(79705/100000:ℝ)*f_4 x := by
  have hp : ((314159/100000 : ℚ) : ℝ) < Real.pi := by
    exact lt_trans (show ((314159/100000 : ℚ) : ℝ) < 3.141592 by norm_num)
      Real.pi_gt_d6
  exact bbBound_from_residual f4Raw (79705/100000) (1/20000) (314159/100000) 6
    (fun u hu => zero_le_one.trans (bbF4Raw_bounds u hu).1)
    (fun _ hu => cosine_le_taylor (314159/100000) 6 (by norm_num) hp ⟨3,rfl⟩ hu)
    (fun z hz a b hab => (show (1/20000:ℝ) ≤ quarticMargin a b by
      unfold quarticMargin
      split_ifs <;> norm_num).trans (quartic_certificate z hz a b hab))
    x hx i j hij

/-- Lemma 2 for the quartic weight at the paper's main parameter. -/
theorem weightedCosine_f4 : WeightedCosine f_4 (79705/100000) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx i j hij
    have h := bbWeighted4_margin x hx i j hij
    linarith only [h]
  · intro x hx
    exact bbF4Raw_bounds _ (bbFold_bounds x hx)
  · norm_num [f_4, f4Raw, min_def]

/-- The strict Bernstein margin proves Lemma 2 at the smaller parameter as well. -/
theorem weightedCosine_f4_star : WeightedCosine f_4 (79704/100000) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx i j hij
    have h := bbWeighted4_margin x hx i j hij
    have hF : f_4 x < 3/2 := (bbF4Raw_bounds _ (bbFold_bounds x hx)).2
    linarith only [h, hF]
  · intro x hx
    exact bbF4Raw_bounds _ (bbFold_bounds x hx)
  · norm_num [f_4, f4Raw, min_def]

#print axioms bernstein_basis_identity
#print axioms bernstein_nonnegative
#print axioms cosine_le_taylor
#print axioms quadratic_certificate
#print axioms weightedCosine_f2
#print axioms quartic_certificate
#print axioms weightedCosine_f4
#print axioms weightedCosine_f4_star

end UniformBlocks
