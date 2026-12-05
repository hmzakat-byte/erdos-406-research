import Erdos406.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.DivMod

open scoped BigOperators

namespace Erdos406

private theorem periodWitness (k : ℕ) :
    ∃ U : ℕ, 4 ^ (3 ^ k) = 1 + 3 ^ (k+1) * U := by
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨U + 3 * 3^k * U^2 + 3*(3^k)^2 * U^3, ?_⟩
    rw [show (3:ℕ)^(k+1) = 3^k*3 from pow_succ _ _, pow_mul, hU]
    rw [pow_succ (3:ℕ) (k+1), pow_succ (3:ℕ) k]
    ring

private theorem fourPeriod (k : ℕ) : Nat.ModEq (3^(k+1)) (4^(3^k)) 1 := by
  obtain ⟨U, hU⟩ := periodWitness k
  rw [hU]
  unfold Nat.ModEq
  simp

private theorem reduceFour (k s : ℕ) :
    Nat.ModEq (3^(k+1)) (4^s) (4^(s % 3^k)) := by
  have h := (fourPeriod k).pow (s / 3^k)
  have hEq : 4^s = 4^(s % 3^k) * (4^(3^k))^(s / 3^k) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [hEq]
  simpa using h.mul_left (4^(s % 3^k))

private theorem digit_congr_of_modEq {k j x y : ℕ} (hj : j ≤ k)
    (h : Nat.ModEq (3^(k+1)) x y) : (x / 3^j) % 3 = (y / 3^j) % 3 := by
  have d : 3^(j+1) ∣ (3:ℕ)^(k+1) := pow_dvd_pow _ (by omega)
  have h' := h.of_dvd d
  unfold Nat.ModEq at h'
  rw [← Nat.mod_mul_right_div_self x (3^j) 3, ← Nat.mod_mul_right_div_self y (3^j) 3]
  rw [← pow_succ (3:ℕ) j, h']

theorem p4_reduceEvenBad (k s : ℕ) : bad k (2*s) ↔ bad k (2*(s % 3^k)) := by
  have h := reduceFour k s
  unfold bad
  rw [pow_mul, pow_mul]
  norm_num only [show (2 : ℕ)^2 = 4 by decide]
  apply forall_congr'
  intro j
  constructor <;> intro H hj
  · rw [← digit_congr_of_modEq (by omega : j ≤ k) h]
    exact H hj
  · rw [digit_congr_of_modEq (by omega : j ≤ k) h]
    exact H hj

private theorem badEven {k n : ℕ} (h : bad k n) : n % 2 = 0 := by
  have hz : (2^n : ℕ) % 3 ≠ 2 := by simpa using h 0 (by omega)
  by_contra hn
  have hn' : n % 2 = 1 := by omega
  have h4 : Nat.ModEq 3 4 1 := by decide
  have ht := (h4.pow (n/2)).mul_left 2
  have hnEq : n = 1 + 2*(n/2) := by omega
  have hpow : 2^n = (2:ℕ) * 4^(n/2) := by
    calc
      2^n = 2^(1 + 2*(n/2)) := by rw [← hnEq]
      _ = 2 * 4^(n/2) := by rw [pow_add, pow_mul]; norm_num
  apply hz
  rw [hpow]
  simpa [Nat.ModEq] using ht

private theorem clean4_of_bad (k s : ℕ) (h : bad k (2*s)) : clean4 k (s : ℤ) = 1 := by
  classical
  have hm : ((s : ℤ) % (3 : ℤ)^k).toNat = s % 3^k := by
    have hCast := Int.natCast_emod s ((3 : ℕ)^k)
    rw [Int.natCast_pow] at hCast
    simpa only [Int.toNat_natCast] using congrArg Int.toNat hCast.symm
  unfold clean4
  rw [hm, if_pos ((p4_reduceEvenBad k s).mp h)]

private theorem clean4_nonneg (k : ℕ) (s : ℤ) : 0 ≤ clean4 k s := by
  classical
  unfold clean4
  split <;> norm_num

private def pairs (m : ℕ) : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m

private def fiber (m : ℕ) (center s : ℤ) : Finset (ℕ × ℕ) :=
  (pairs m).filter (fun ab => center + (ab.1 : ℤ) - (ab.2 : ℤ) = s)

private theorem fiber_card_left (m : ℕ) (center s : ℤ) (h : center ≤ s) :
    (fiber m center s).card = m - (s-center).toNat := by
  let d := (s-center).toNat
  have hd : (d : ℤ) = s-center := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  change (fiber m center s).card = m - d
  rw [← Finset.card_range (m-d)]
  symm
  apply Finset.card_nbij' (fun a : ℕ => (a+d,a)) (fun ab => ab.2)
  · intro a ha
    simp only [Finset.mem_range] at ha
    simp only [fiber, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro ab hab
    obtain ⟨a,b⟩ := ab
    simp only [fiber, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    simp only [Finset.mem_range]
    omega
  · intros
    rfl
  · intro ab hab
    obtain ⟨a,b⟩ := ab
    simp only [fiber, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    congr 1
    omega

private theorem fiber_card_right (m : ℕ) (center s : ℤ) (h : s ≤ center) :
    (fiber m center s).card = m - (center-s).toNat := by
  let d := (center-s).toNat
  have hd : (d : ℤ) = center-s := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  change (fiber m center s).card = m - d
  rw [← Finset.card_range (m-d)]
  symm
  apply Finset.card_nbij' (fun a : ℕ => (a,a+d)) (fun ab => ab.1)
  · intro a ha
    simp only [Finset.mem_range] at ha
    simp only [fiber, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro ab hab
    obtain ⟨a,b⟩ := ab
    simp only [fiber, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    simp only [Finset.mem_range]
    omega
  · intros
    rfl
  · intro ab hab
    obtain ⟨a,b⟩ := ab
    simp only [fiber, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    congr 1
    omega

private theorem fibers_le_triangle (B : Finset ℤ) (k N : ℕ) (center : ℤ)
    (hN : 0 < N) (hB : ∀ s ∈ B, clean4 k s = 1) :
    (∑ s ∈ B, ((fiber N center s).card : ℝ)) ≤
      (N : ℝ) * triangleCleanTotal k N center := by
  classical
  let F : ℕ × ℕ → ℤ := fun ab => center + (ab.1 : ℤ) - (ab.2 : ℤ)
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  calc
    _ = ∑ s ∈ B, ∑ _ab ∈ (pairs N).filter (fun ab => F ab = s), clean4 k s := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hB s hs]
      simp [fiber, F]
    _ = ∑ ab ∈ (pairs N).filter (fun ab => F ab ∈ B), clean4 k (F ab) :=
      Finset.sum_fiberwise_eq_sum_filter' _ _ _ _
    _ ≤ ∑ ab ∈ pairs N, clean4 k (F ab) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ab _ _ => clean4_nonneg k (F ab))
    _ = _ := by
      rw [pairs, Finset.sum_product]
      unfold triangleCleanTotal
      dsimp [F]
      field_simp

private theorem midpointFibers (m : ℕ) (lo hi s : ℤ)
    (hs : lo ≤ s ∧ s ≤ hi) (hdiff : 2*(hi-lo) ≤ (m : ℤ)) :
    (3/2 : ℝ)*(m : ℝ) ≤
      ((fiber m ((lo+hi)/2) s).card : ℝ) + ((fiber m ((lo+hi+1)/2) s).card : ℝ) := by
  let c := (lo+hi)/2
  let d := (lo+hi+1)/2
  have hc : lo ≤ c := by omega
  have hd : d ≤ hi := by omega
  have hz : c + d = lo + hi := by omega
  have hcd : c ≤ d ∧ d ≤ c+1 := by omega
  change (3/2 : ℝ)*(m : ℝ) ≤ ((fiber m c s).card : ℝ) + ((fiber m d s).card : ℝ)
  rcases le_or_gt s c with hsc | hsc
  · have hsd : s ≤ d := by omega
    rw [fiber_card_right m c s hsc, fiber_card_right m d s hsd]
    have h1i : ((c-s).toNat : ℤ) = c-s := Int.toNat_of_nonneg (by omega)
    have h2i : ((d-s).toNat : ℤ) = d-s := Int.toNat_of_nonneg (by omega)
    have h1 : (c-s).toNat ≤ m := by omega
    have h2 : (d-s).toNat ≤ m := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    have h3i : (2:ℤ)*(((c-s).toNat : ℤ) + (d-s).toNat) ≤ m := by omega
    have h3 : (2:ℝ)*(((c-s).toNat : ℝ) + (d-s).toNat) ≤ m := by
      exact_mod_cast h3i
    linarith
  · have hds : d ≤ s := by omega
    rw [fiber_card_left m c s hsc.le, fiber_card_left m d s hds]
    have h1i : ((s-c).toNat : ℤ) = s-c := Int.toNat_of_nonneg (by omega)
    have h2i : ((s-d).toNat : ℤ) = s-d := Int.toNat_of_nonneg (by omega)
    have h1 : (s-c).toNat ≤ m := by omega
    have h2 : (s-d).toNat ≤ m := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    have h3i : (2:ℤ)*(((s-c).toNat : ℤ) + (s-d).toNat) ≤ m := by omega
    have h3 : (2:ℝ)*(((s-c).toNat : ℝ) + (s-d).toNat) ≤ m := by
      exact_mod_cast h3i
    linarith

/-- The two triangles covering the even exponents in an interval. -/
theorem quartic_smoothing_lower (k start N : ℕ) (hN : 1 ≤ N) :
    ∃ c d : ℤ, (3/2 : ℝ)*(unresolved k start N : ℝ) ≤
      triangleCleanTotal k N c + triangleCleanTotal k N d := by
  classical
  let offsets := (Finset.range N).filter (fun i => bad k (start+i))
  let F : ℕ → ℤ := fun i => (((start+i)/2 : ℕ) : ℤ)
  let B := offsets.image F
  let lo : ℤ := ((start : ℤ)+1)/2
  let hi : ℤ := ((start : ℤ)+N-1)/2
  let c := (lo+hi)/2
  let d := (lo+hi+1)/2
  have hEven (i : ℕ) (h : i ∈ offsets) : (start+i) % 2 = 0 :=
    badEven (Finset.mem_filter.mp h).2
  have hCard : B.card = unresolved k start N := by
    change (offsets.image F).card = offsets.card
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    have hi0 := hEven i hi
    have hj0 := hEven j hj
    dsimp [F] at hij
    omega
  have hInside (s : ℤ) (hs : s ∈ B) : lo ≤ s ∧ s ≤ hi := by
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hs
    have hi0 := hEven i hi'
    have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi').1
    dsimp [F, lo, hi]
    omega
  have hClean (s : ℤ) (hs : s ∈ B) : clean4 k s = 1 := by
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hs
    have hi0 := hEven i hi'
    apply clean4_of_bad
    change bad k (2*((start+i)/2))
    rw [show 2*((start+i)/2) = start+i by omega]
    exact (Finset.mem_filter.mp hi').2
  have hdiff : 2*(hi-lo) ≤ (N : ℤ) := by dsimp [hi, lo]; omega
  have hS := Finset.sum_le_sum (fun s hs =>
    midpointFibers N lo hi s (hInside s hs) hdiff)
  have hLeft := fibers_le_triangle B k N c (by omega) hClean
  have hRight := fibers_le_triangle B k N d (by omega) hClean
  rw [Finset.sum_add_distrib] at hS
  change (∑ _s ∈ B, (3/2 : ℝ)*(N : ℝ)) ≤
    (∑ s ∈ B, ((fiber N c s).card : ℝ)) + (∑ s ∈ B, ((fiber N d s).card : ℝ)) at hS
  simp only [Finset.sum_const, nsmul_eq_mul, hCard] at hS
  refine ⟨c,d,?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  apply le_of_mul_le_mul_left _ hN0
  nlinarith only [hS, hLeft, hRight]

end Erdos406

#print axioms Erdos406.quartic_smoothing_lower
#print axioms Erdos406.p4_reduceEvenBad
