import Erdos406.Paper4FourierLifts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Geometric sums of characters over unsmoothed intervals. -/

open Finset
open scoped BigOperators

namespace Erdos406

open Paper4MassAux Paper4TriangleAux

/-- The norm of the character sum over an interval of length `M`. -/
noncomputable def rawFourierNorm (M q t : ℕ) : ℝ := ‖amplitude q M t‖

theorem raw_fourier_norm_at_zero (M q : ℕ) : rawFourierNorm M q 0 = M := by
  rw [rawFourierNorm, amplitude_zero, Complex.norm_natCast]

theorem raw_fourier_norm_scale (M q t : ℕ) (hq : 0 < q) :
    rawFourierNorm M (q*3) (3*t) = rawFourierNorm M q t := by
  unfold rawFourierNorm amplitude
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [show (((3*t : ℕ) : ℤ)*(s : ℤ)) = 3*((t : ℤ)*(s : ℤ)) by push_cast; ring]
  exact exp_scale q _ hq

private theorem norm_exp_two_mul_I_sub_one (x : ℝ) :
    ‖Complex.exp (2*(x:ℂ)*Complex.I)-1‖ = 2*|Real.sin x| := by
  have hdiff :
      Complex.exp ((x:ℂ)*Complex.I)-Complex.exp (-(x:ℂ)*Complex.I) =
      2*(Real.sin x:ℂ)*Complex.I := by
    simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  have hfactor :
      Complex.exp (2*(x:ℂ)*Complex.I)-1 =
      Complex.exp ((x:ℂ)*Complex.I)*(2*(Real.sin x:ℂ)*Complex.I) := by
    rw [← hdiff, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show (x:ℂ)*Complex.I + (x:ℂ)*Complex.I = 2*(x:ℂ)*Complex.I by ring,
      show (x:ℂ)*Complex.I + (-(x:ℂ))*Complex.I = 0 by ring, Complex.exp_zero]
  rw [hfactor, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Complex.norm_two, Complex.norm_I, Real.norm_eq_abs, one_mul, mul_one]

/-- On a nonzero frequency the nearest-integer distance is
`min t (q-t) / q`. The bound is uniform in the interval length. -/
theorem raw_fourier_norm_le (M q t : ℕ) (ht : 0 < t) (htq : t < q) :
    rawFourierNorm M q t ≤ (q : ℝ)/(2*(min t (q-t) : ℕ)) := by
  let d := min t (q-t)
  let x := Real.pi*(t:ℝ)/(q:ℝ)
  let y := Real.pi*(d:ℝ)/(q:ℝ)
  have hq : 0 < q := by omega
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hd : 0 < d := lt_min ht (by omega)
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hleft : d ≤ t := min_le_left _ _
  have hright : d ≤ q-t := min_le_right _ _
  have hhalf : 2*d ≤ q := by omega
  have hsin : Real.sin x = Real.sin y := by
    by_cases h : t ≤ q-t
    · simp [x, y, d, min_eq_left h]
    · have he : y = Real.pi-x := by
        dsimp [x, y, d]
        rw [min_eq_right (by omega : q-t ≤ t), Nat.cast_sub htq.le]
        field_simp [hqr.ne']
        ring
      rw [he, Real.sin_pi_sub]
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hypi : y ≤ Real.pi/2 := by
    dsimp [y]
    apply (div_le_iff₀ hqr).2
    have H := mul_le_mul_of_nonneg_left
      (show 2*(d:ℝ) ≤ q by exact_mod_cast hhalf) Real.pi_pos.le
    calc
      _ = (Real.pi*(2*(d:ℝ)))/2 := by ring
      _ ≤ (Real.pi*(q:ℝ))/2 := div_le_div_of_nonneg_right H (by norm_num)
      _ = _ := by ring
  have hc : cExp q (t:ℤ) = Complex.exp (2*(x:ℂ)*Complex.I) := by
    unfold cExp
    congr 1
    dsimp [x]
    push_cast
    ring
  have hden : 4*(d:ℝ)/(q:ℝ) ≤ ‖cExp q (t:ℤ)-1‖ := by
    rw [hc, norm_exp_two_mul_I_sub_one, hsin]
    have hs := Real.mul_le_sin hy hypi
    have hy' : 2 / Real.pi * y = 2*(d:ℝ)/(q:ℝ) := by
      dsimp [y]
      field_simp [Real.pi_ne_zero, hqr.ne']
      ring
    rw [hy'] at hs
    calc
      _ = 2*(2*(d:ℝ)/(q:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans (le_abs_self _)) (by norm_num)
  have hh : 0 < 4*(d:ℝ)/(q:ℝ) := by positivity
  have hn := hh.trans_le hden
  have hne : cExp q (t:ℤ) ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hn)
  have hp (s : ℕ) : cExp q ((t:ℤ)*(s:ℤ)) = cExp q (t:ℤ)^s := by
    induction s with
    | zero => simp [cExp_zero]
    | succ s ih => rw [Int.natCast_succ, mul_add, mul_one, cExp_add, ih, pow_succ]
  unfold rawFourierNorm amplitude
  simp_rw [hp]
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖cExp q (t:ℤ)^M-1‖ ≤ 2 := by
    calc
      _ ≤ ‖cExp q (t:ℤ)^M‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, exp_norm]
  calc
    _ ≤ 2/‖cExp q (t:ℤ)-1‖ := div_le_div_of_nonneg_right hnum hn.le
    _ ≤ 2/(4*(d:ℝ)/(q:ℝ)) := div_le_div_of_nonneg_left (by norm_num) hh hden
    _ = _ := by
      change 2/(4*(d:ℝ)/(q:ℝ)) = (q:ℝ)/(2*(d:ℝ))
      field_simp [hdr.ne', hqr.ne']
      ring

private theorem reciprocal_sum_succ_le (n : ℕ) :
    (∑ i ∈ range (n+1), (1:ℝ)/(↑(i+1):ℝ)) ≤ 1 + Real.log (↑(n+1):ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let x := (↑(n+1):ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x+1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx hx')
    have hsub : x/(x+1)-1 = -(1/(x+1)) := by
      calc
        _ = x/(x+1) - (x+1)/(x+1) := by rw [div_self hx'.ne']
        _ = _ := by rw [← sub_div]; ring
    rw [Real.log_div hx.ne' hx'.ne', hsub] at hlog
    have hcast : ((↑(n+1+1):ℝ)) = x+1 := by simp only [x, Nat.cast_add, Nat.cast_one]
    rw [sum_range_succ, hcast]
    change (∑ i ∈ range (n+1), (1:ℝ)/(↑(i+1):ℝ)) ≤ 1 + Real.log x at ih
    linarith

private theorem sum_nearest_reciprocals (n : ℕ) :
    (∑ t ∈ (range (2*n+1)).erase 0, (1:ℝ)/(min t ((2*n+1)-t):ℕ)) =
      2 * ∑ i ∈ range n, (1:ℝ)/(↑(i+1):ℝ) := by
  let lo : ℕ → ℕ := fun i => i+1
  let hi : ℕ → ℕ := fun i => (2*n+1)-(i+1)
  have hdis : Disjoint ((range n).image lo) ((range n).image hi) := by
    refine disjoint_left.2 fun t ht ht' => ?_
    obtain ⟨i, hi₀, hit⟩ := mem_image.1 ht
    obtain ⟨j, hj₀, hjt⟩ := mem_image.1 ht'
    simp only [lo, hi] at hit hjt
    rw [mem_range] at hi₀ hj₀
    omega
  have he : (range (2*n+1)).erase 0 = (range n).image lo ∪ (range n).image hi := by
    ext t
    simp only [mem_erase, mem_range, mem_union, mem_image, lo, hi]
    constructor
    · rintro ⟨ht₀, ht⟩
      by_cases hl : t ≤ n
      · exact Or.inl ⟨t-1, by omega, by omega⟩
      · exact Or.inr ⟨2*n-t, by omega, by omega⟩
    · rintro (⟨i, hi₀, rfl⟩ | ⟨i, hi₀, rfl⟩)
      · omega
      · omega
  have hinj₀ : Set.InjOn lo (range n : Set ℕ) := by
    intro i _ j _ h
    dsimp [lo] at h
    omega
  have hinj₁ : Set.InjOn hi (range n : Set ℕ) := by
    intro i hi₀ j hj₀ h
    change i ∈ range n at hi₀
    change j ∈ range n at hj₀
    rw [mem_range] at hi₀ hj₀
    dsimp [hi] at h
    omega
  have hm₀ (i : ℕ) (hi₀ : i ∈ range n) :
      min (lo i) ((2*n+1)-lo i) = i+1 := by
    rw [mem_range] at hi₀
    dsimp [lo]
    exact min_eq_left (by omega)
  have hm₁ (i : ℕ) (hi₀ : i ∈ range n) :
      min (hi i) ((2*n+1)-hi i) = i+1 := by
    rw [mem_range] at hi₀
    dsimp [hi]
    rw [min_eq_right (by omega)]
    omega
  rw [he, sum_union hdis, sum_image hinj₀, sum_image hinj₁]
  have hsum₀ :
      (∑ i ∈ range n, (1:ℝ)/(min (lo i) ((2*n+1)-lo i):ℕ)) =
        ∑ i ∈ range n, (1:ℝ)/(↑(i+1):ℝ) :=
    sum_congr rfl fun i hi₀ => by rw [hm₀ i hi₀]
  have hsum₁ :
      (∑ i ∈ range n, (1:ℝ)/(min (hi i) ((2*n+1)-hi i):ℕ)) =
        ∑ i ∈ range n, (1:ℝ)/(↑(i+1):ℝ) :=
    sum_congr rfl fun i hi₀ => by rw [hm₁ i hi₀]
  rw [hsum₀, hsum₁, two_mul]

/-- Summing the unsmoothed bounds over the paired nonzero frequencies. -/
theorem raw_nonzero_mass (M q : ℕ) (hq : Odd q) :
    (∑ t ∈ (range q).erase 0, rawFourierNorm M q t) ≤ (q:ℝ)*(1+Real.log q) := by
  rcases hq with ⟨n, rfl⟩
  have hlog : (∑ i ∈ range n, (1:ℝ)/(↑(i+1):ℝ)) ≤ 1+Real.log (↑(2*n+1):ℝ) := by
    cases n with
    | zero => norm_num
    | succ n =>
      refine (reciprocal_sum_succ_le n).trans (add_le_add_left (Real.log_le_log (by positivity) ?_) _)
      exact_mod_cast (show n+1 ≤ 2*(n+1)+1 by omega)
  calc
    _ ≤ ∑ t ∈ (range (2*n+1)).erase 0, (↑(2*n+1):ℝ)/(2*(min t ((2*n+1)-t):ℕ)) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨ht₀, htq⟩ := mem_erase.mp ht
      exact raw_fourier_norm_le M _ t (Nat.pos_of_ne_zero ht₀) (mem_range.mp htq)
    _ = ((↑(2*n+1):ℝ)/2) * ∑ t ∈ (range (2*n+1)).erase 0, (1:ℝ)/(min t ((2*n+1)-t):ℕ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      simp only [div_mul_div_comm, mul_one]
    _ ≤ _ := by
      rw [sum_nearest_reciprocals, ← mul_assoc, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)

#print axioms raw_fourier_norm_at_zero
#print axioms raw_fourier_norm_scale
#print axioms raw_fourier_norm_le
#print axioms raw_nonzero_mass

end Erdos406
