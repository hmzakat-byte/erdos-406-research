import Erdos406.Paper4FromPrimitive

/-! The Fourier coefficients and triangular estimate for the first digit hit. -/

open Finset
open scoped BigOperators

namespace Erdos406

open Paper4TriangleAux

/-- The periodic indicator for a first hit at position `k+1` on even exponents. -/
noncomputable def firstHitIndicator (k : ℕ) (s : ℤ) : ℝ :=
  clean4 k s - clean4 (k+1) s

/-- The same triangular average as for the clean-word indicator. -/
noncomputable def triangleHitTotal (k m : ℕ) (c : ℤ) : ℝ :=
  triangleCleanTotal k m c - triangleCleanTotal (k+1) m c

theorem triangleHitTotal_eq_sum (k m : ℕ) (c : ℤ) :
    triangleHitTotal k m c =
      (∑ a ∈ range m, ∑ b ∈ range m, firstHitIndicator k (c + (a:ℤ) - (b:ℤ))) /
        (m : ℝ) := by
  simp only [triangleHitTotal, triangleCleanTotal, firstHitIndicator, sum_sub_distrib,
    sub_div]

theorem sum_frequency_split {α : Type*} [AddCommMonoid α] (q : ℕ) (f : ℕ → α) :
    (∑ t ∈ range (q*3), f t) =
      (∑ t ∈ range q, f (3*t)) +
        ∑ t ∈ (range (q*3)).filter (fun t => ¬ 3 ∣ t), f t := by
  have he : (∑ t ∈ range q, f (3*t)) =
      ∑ t ∈ (range (q*3)).filter (fun t => 3 ∣ t), f t := by
    refine sum_bij (fun t _ => 3*t) ?_ ?_ ?_ ?_
    · intro t ht
      change 3*t ∈ (range (q*3)).filter (fun t => 3 ∣ t)
      have htq := mem_range.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right 3 t⟩
    · intro a _ b _ hab
      change 3*a = 3*b at hab
      omega
    · intro t ht
      obtain ⟨ht', z, rfl⟩ := mem_filter.mp ht
      have htz := mem_range.mp ht'
      exact ⟨z, mem_range.mpr (by omega), rfl⟩
    · intro t _
      rfl
  rw [he, sum_filter_add_sum_filter_not]

private theorem phase_lift (k t : ℕ) (s : ℤ) :
    cExp (3^(k+1)) (-((3*t : ℕ):ℤ)*s) = cExp (3^k) (-(t:ℤ)*s) := by
  rw [pow_succ]
  have hphase : -((3*t : ℕ):ℤ)*s = 3 * (-(t:ℤ)*s) := by
    push_cast
    ring
  rw [hphase, exp_scale _ _ (by positivity)]

private theorem primitive_normalized_split (k : ℕ) (f g : ℕ → ℂ)
    (hfg : ∀ t, f (3*t) = g t) :
    (∑ t ∈ range (3^(k+1)), primitive (k+1) (t:ℤ) * f t) / ((3^(k+1):ℕ):ℂ) =
      (2/3 : ℂ) * ((∑ t ∈ range (3^k), primitive k (t:ℤ) * g t) / ((3^k:ℕ):ℂ)) +
      (∑ t ∈ (range (3^(k+1))).filter (fun t => ¬3 ∣ t),
        primitive (k+1) (t:ℤ) * f t) / ((3^(k+1):ℕ):ℂ) := by
  have he :
      (∑ t ∈ range (3^k), primitive (k+1) ((3*t : ℕ):ℤ) * f (3*t)) =
        2 * ∑ t ∈ range (3^k), primitive k (t:ℤ) * g t := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, primitive_lift, hfg, mul_assoc]
  rw [show (3:ℕ)^(k+1) = ((3:ℕ)^k)*3 from pow_succ _ _, sum_frequency_split, he, add_div]
  congr 1
  push_cast
  ring

/-- At the inherited frequencies the normalized coefficient is one third of
the lower-level coefficient, and at the top primitive frequencies it is
minus the higher-level coefficient. -/
theorem firstHit_fourier (k : ℕ) (s : ℤ) :
    (firstHitIndicator k s : ℂ) =
      (clean4 k s : ℂ)/3 -
        (∑ t ∈ (range (3^(k+1))).filter (fun t => ¬3 ∣ t),
          primitive (k+1) (t:ℤ) * cExp (3^(k+1)) (-(t:ℤ)*s)) / ((3^(k+1):ℕ):ℂ) := by
  have h := clean4_fourier (k+1) s
  rw [primitive_normalized_split k _ _ (fun t => phase_lift k t s),
    ← clean4_fourier k s] at h
  rw [firstHitIndicator, Complex.ofReal_sub, h]
  ring

private theorem triangleHit_fourier (k m : ℕ) (c : ℤ) :
    (triangleHitTotal k m c : ℂ) =
      (triangleCleanTotal k m c : ℂ)/3 -
        (∑ t ∈ (range (3^(k+1))).filter (fun t => ¬3 ∣ t),
          primitive (k+1) (t:ℤ) * cExp (3^(k+1)) (-(t:ℤ)*c) *
            (triFourierNorm m (3^(k+1)) t : ℂ)) / ((3^(k+1):ℕ):ℂ) := by
  have h := triangle_fourier (k+1) m c
  simp_rw [mul_assoc] at h ⊢
  have hs (t : ℕ) :
      cExp (3^(k+1)) (-((3*t : ℕ):ℤ)*c) * (triFourierNorm m (3^(k+1)) (3*t):ℂ) =
        cExp (3^k) (-(t:ℤ)*c) * (triFourierNorm m (3^k) t:ℂ) := by
    rw [phase_lift, show (3:ℕ)^(k+1) = ((3:ℕ)^k)*3 from pow_succ _ _,
      tri_norm_scale m _ t (by positivity)]
  rw [primitive_normalized_split k _ _ hs] at h
  have h' := triangle_fourier k m c
  simp_rw [mul_assoc] at h'
  rw [← h'] at h
  rw [triangleHitTotal, Complex.ofReal_sub, h]
  ring

/-- Equation (6) of the uniform-blocks paper. -/
theorem quartic_triangle_hit (k m : ℕ) (c : ℤ) (hm : 1 ≤ m) :
    |triangleHitTotal k m c - (m:ℝ)*(2/3:ℝ)^k/3| < (116/100:ℝ)*p4A^k := by
  let q := (3:ℕ)^(k+1)
  let T := (range q).filter (fun t => ¬3 ∣ t)
  let K := p4Beta*p4A^(k+1)
  let X := (∑ t ∈ T, primitive (k+1) (t:ℤ) * cExp q (-(t:ℤ)*c) *
      (triFourierNorm m q t : ℂ)) / (q:ℂ)
  let M := (m:ℝ)*(2/3:ℝ)^k
  have hq : 0 < (q:ℝ) := by dsimp [q]; positivity
  have hA0 : 0 < p4A := by unfold p4A quadRho; positivity
  have hK : 0 ≤ K := (norm_nonneg _).trans (quartic_primitive (k+1) 1 (by omega) (by norm_num))
  have hmass : (∑ t ∈ T, triFourierNorm m q t) ≤ 2*((3^k:ℕ):ℝ) := by
    dsimp [T,q]
    rw [tri_primitive_mass _ _ hm (by omega), Nat.add_sub_cancel]
    apply (div_le_iff₀ (show 0 < (m:ℝ) by exact_mod_cast hm)).2
    have hd : min (m % 3^(k+1)) (min (3^k) (3^(k+1)-m % 3^(k+1))) ≤ m :=
      (min_le_left _ _).trans (Nat.mod_le _ _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
  have hX : ‖X‖ ≤ (2/3:ℝ)*K := by
    dsimp [X]
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hq).2
    apply (norm_sum_le _ _).trans
    calc
      _ = ∑ t ∈ T, ‖primitive (k+1) (t:ℤ)‖ * triFourierNorm m q t := by
        refine sum_congr rfl fun t _ => ?_
        simp only [norm_mul, exp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (tri_nonneg m q t)]
      _ ≤ ∑ t ∈ T, K * triFourierNorm m q t := by
        refine sum_le_sum fun t ht => ?_
        have hndvd : ¬ (3 : ℤ) ∣ (t : ℤ) := by
          exact_mod_cast (mem_filter.mp ht).2
        exact mul_le_mul_of_nonneg_right (quartic_primitive _ _ (by omega) hndvd)
          (tri_nonneg _ _ _)
      _ ≤ K*(2*((3^k:ℕ):ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hmass hK
      _ = (2/3:ℝ)*K*(q:ℝ) := by
        dsimp [q]
        push_cast
        rw [pow_succ (3:ℝ) k]
        ring
  have htf := triangleHit_fourier k m c
  change (triangleHitTotal k m c : ℂ) = (triangleCleanTotal k m c : ℂ)/3 - X at htf
  have hError : ((triangleHitTotal k m c - M/3 : ℝ) : ℂ) =
      ((triangleCleanTotal k m c - M : ℝ) : ℂ)/3 - X := by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat, htf]
    ring
  have hb : p4Beta ≤ 746/1000 := by norm_num [p4Beta, f4, quadRho, min_def]
  have hs : Real.sqrt quadRho ≤ (1789/2000:ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num [quadRho])
  have ha : p4A ≤ (1789/1000:ℝ) := by unfold p4A; linarith
  have hc : (794/1000:ℝ)/3 + (2/3:ℝ)*(p4Beta*p4A) < 116/100 := by
    have h := mul_le_mul hb ha hA0.le (by norm_num : (0:ℝ) ≤ 746/1000)
    linarith
  change |triangleHitTotal k m c - M/3| < _
  calc
    _ = ‖((triangleCleanTotal k m c - M : ℝ) : ℂ)/3 - X‖ := by
      rw [← hError, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖((triangleCleanTotal k m c - M : ℝ) : ℂ)/3‖ + ‖X‖ := norm_sub_le _ _
    _ = |triangleCleanTotal k m c - M|/3 + ‖X‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    _ < (794/1000:ℝ)*p4A^k/3 + (2/3:ℝ)*K := by
      exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right (quartic_triangle k m c hm)
        (by norm_num)) hX
    _ = ((794/1000:ℝ)/3 + (2/3:ℝ)*(p4Beta*p4A))*p4A^k := by
      dsimp [K]
      rw [pow_succ]
      ring
    _ < _ := mul_lt_mul_of_pos_right hc (pow_pos hA0 k)

#print axioms triangleHitTotal_eq_sum
#print axioms sum_frequency_split
#print axioms firstHit_fourier
#print axioms quartic_triangle_hit

end Erdos406
