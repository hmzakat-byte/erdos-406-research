import Erdos406.Paper4FourierLifts

/-! The sum of the nonconstant Fourier terms, with the explicit constant. -/

open Finset
open scoped BigOperators

namespace Erdos406.Paper4TriangleAux

noncomputable def errCoeff (k m t : ℕ) : ℝ :=
  ‖primitive k (t : ℤ)‖ * triFourierNorm m (3^k) t

noncomputable def errSum (k m : ℕ) : ℝ :=
  (∑ t ∈ (range (3^k)).erase 0, errCoeff k m t) / ((3^k : ℕ) : ℝ)

lemma tri_nonneg (m q t : ℕ) : 0 ≤ triFourierNorm m q t := by
  unfold triFourierNorm
  positivity

private lemma err_step
    (hPrimitive : ∀ (r : ℕ) (t : ℤ), 1 ≤ r → ¬ (3 : ℤ) ∣ t →
      ‖primitive r t‖ ≤ p4Beta*p4A^r)
    (k m : ℕ) (hm : 1 ≤ m) :
    errSum (k+1) m ≤ (2/3 : ℝ)*errSum k m + (2/3 : ℝ)*p4Beta*p4A^(k+1) := by
  let q := (3 : ℕ)^k
  let K := p4Beta*p4A^(k+1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp : (3 : ℕ)^(k+1) = q*3 := pow_succ _ _
  have hK : 0 ≤ K := (norm_nonneg _).trans (hPrimitive (k+1) 1 (by omega) (by norm_num))
  have hlift (t : ℕ) : errCoeff (k+1) m (3*t) = 2*errCoeff k m t := by
    unfold errCoeff
    rw [Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    rw [primitive_lift, norm_mul, hp, tri_norm_scale m q t hq]
    norm_num
    ring
  have hprim :
      ((range (q*3)).erase 0).filter (fun t => ¬ 3 ∣ t) =
        (range (q*3)).filter (fun t => ¬ 3 ∣ t) := by
    ext t
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, ht⟩, hn⟩
      exact ⟨ht, hn⟩
    · rintro ⟨ht, hn⟩
      exact ⟨⟨fun h => hn (h ▸ dvd_zero 3), ht⟩, hn⟩
  have hmul :
      (∑ t ∈ (range q).erase 0, 2*errCoeff k m t) =
        ∑ t ∈ ((range (q*3)).erase 0).filter (fun t => 3 ∣ t), errCoeff (k+1) m t := by
    refine sum_bij (fun t _ => 3*t) ?_ ?_ ?_ ?_
    · intro t ht
      change 3*t ∈ ((range (q*3)).erase 0).filter (fun t => 3 ∣ t)
      obtain ⟨ht0, htq⟩ := mem_erase.mp ht
      have htl : t < q := mem_range.mp htq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩,
        dvd_mul_right 3 t⟩
    · intro a _ b _ hab
      change 3*a = 3*b at hab
      omega
    · intro t ht
      obtain ⟨ht', z, hz⟩ := mem_filter.mp ht
      obtain ⟨ht0, htq⟩ := mem_erase.mp ht'
      have htl : t < q*3 := mem_range.mp htq
      exact ⟨z, mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩, hz.symm⟩
    · intro t _
      exact (hlift t).symm
  have hdecomp := sum_filter_add_sum_filter_not ((range (q*3)).erase 0)
    (fun t => 3 ∣ t) (errCoeff (k+1) m)
  rw [← hmul, ← mul_sum, hprim] at hdecomp
  have hmass0 :
      (∑ t ∈ (range ((3 : ℕ)^(k+1))).filter (fun t => ¬ 3 ∣ t),
        triFourierNorm m ((3 : ℕ)^(k+1)) t) ≤ 2*(q : ℝ) := by
    rw [tri_primitive_mass m (k+1) hm (by omega)]
    simp only [Nat.add_sub_cancel]
    apply (div_le_iff₀ (show 0 < (m : ℝ) by exact_mod_cast hm)).2
    have hd : min (m % 3^(k+1)) (min (3^k) (3^(k+1)-m % 3^(k+1))) ≤ m :=
      (min_le_left _ _).trans (Nat.mod_le _ _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
  have hmass : (∑ t ∈ (range (q*3)).filter (fun t => ¬ 3 ∣ t),
      errCoeff (k+1) m t) ≤ K * (2*(q : ℝ)) := by
    have hh : (∑ t ∈ (range (q*3)).filter (fun t => ¬ 3 ∣ t),
      triFourierNorm m (q*3) t) ≤ 2*(q : ℝ) := by rwa [hp] at hmass0
    calc
      _ ≤ ∑ t ∈ (range (q*3)).filter (fun t => ¬ 3 ∣ t),
          K * triFourierNorm m (q*3) t := by
        refine sum_le_sum fun t ht => ?_
        have hndvd : ¬ (3 : ℤ) ∣ (t : ℤ) := by
          exact_mod_cast (mem_filter.mp ht).2
        unfold errCoeff
        rw [hp]
        exact mul_le_mul_of_nonneg_right (hPrimitive _ _ (by omega) hndvd) (tri_nonneg m _ t)
      _ = K * ∑ t ∈ (range (q*3)).filter (fun t => ¬ 3 ∣ t),
          triFourierNorm m (q*3) t := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hK
  unfold errSum
  rw [hp, ← hdecomp]
  calc
    _ ≤ (2 * (∑ t ∈ (range q).erase 0, errCoeff k m t) + K*(2*(q : ℝ))) /
        ((q*3 : ℕ) : ℝ) := by
      exact div_le_div_of_nonneg_right (add_le_add_left hmass _) (by positivity)
    _ = _ := by
      change (2 * (∑ t ∈ (range q).erase 0, errCoeff k m t) + K*(2*(q : ℝ))) /
        ((q*3 : ℕ) : ℝ) =
        (2/3 : ℝ)*((∑ t ∈ (range q).erase 0, errCoeff k m t) / (q : ℝ)) +
          (2/3 : ℝ)*p4Beta*p4A^(k+1)
      push_cast
      dsimp [K]
      field_simp [hqr.ne']
      <;> ring

private lemma step_constant :
    (2/3 : ℝ)*(794/1000) + (2/3 : ℝ)*p4Beta*p4A ≤ (794/1000 : ℝ)*p4A := by
  have hb : p4Beta ≤ 746/1000 := by norm_num [p4Beta, f4, quadRho, min_def]
  have hs : (1785/2000 : ℝ) ≤ Real.sqrt quadRho := by
    apply Real.le_sqrt_of_sq_le
    norm_num [quadRho]
  have ha : (1785/1000 : ℝ) ≤ p4A := by unfold p4A; linarith
  have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ p4A by linarith)
  nlinarith

lemma err_lt
    (hPrimitive : ∀ (r : ℕ) (t : ℤ), 1 ≤ r → ¬ (3 : ℤ) ∣ t →
      ‖primitive r t‖ ≤ p4Beta*p4A^r)
    (k m : ℕ) (hm : 1 ≤ m) :
    errSum k m < (794/1000 : ℝ)*p4A^k := by
  induction k with
  | zero => norm_num [errSum]
  | succ k ih =>
      refine (err_step hPrimitive k m hm).trans_lt ?_
      calc
        _ < (2/3 : ℝ)*((794/1000 : ℝ)*p4A^k) +
            (2/3 : ℝ)*p4Beta*p4A^(k+1) := by
          exact add_lt_add_right (mul_lt_mul_of_pos_left ih (by norm_num)) _
        _ = ((2/3 : ℝ)*(794/1000) + (2/3 : ℝ)*p4Beta*p4A)*p4A^k := by
          rw [pow_succ]
          ring
        _ ≤ _ := by
          rw [pow_succ]
          simpa only [mul_assoc, mul_comm, mul_left_comm] using
            mul_le_mul_of_nonneg_right step_constant (by unfold p4A; positivity : 0 ≤ p4A^k)

#print axioms err_lt

end Erdos406.Paper4TriangleAux
