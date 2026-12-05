import Erdos406.Paper4Mass

/-! Removing the frequencies of denominator dividing a smaller power of three. -/

open Finset
open scoped BigOperators

namespace Erdos406

open Paper4MassAux

private lemma tri_scale (m u t : ℕ) (hu : 0 < u) :
    triFourierNorm m (3*u) (3*t) = triFourierNorm m u t := by
  have hs : amplitude (3*u) m (3*t) = amplitude u m t := by
    refine sum_congr rfl fun a _ => ?_
    unfold cExp
    congr 1
    push_cast
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    field_simp
    <;> ring
  change ‖amplitude (3*u) m (3*t)‖^2 / (m : ℝ) =
    ‖amplitude u m t‖^2 / (m : ℝ)
  rw [hs]

private lemma tri_strip (m u : ℕ) (hu : 0 < u) :
    (∑ t ∈ (range (3*u)).filter (fun t => ¬ 3 ∣ t), triFourierNorm m (3*u) t) =
       (∑ t ∈ (range (3*u)).erase 0, triFourierNorm m (3*u) t) -
        ∑ t ∈ (range u).erase 0, triFourierNorm m u t := by
  have hmul :
      (∑ t ∈ (range u), triFourierNorm m u t) =
        ∑ t ∈ (range (3*u)).filter (fun t => 3 ∣ t), triFourierNorm m (3*u) t := by
    refine sum_bij (fun t _ => 3*t) ?_ ?_ ?_ ?_
    · intro t ht
      change 3*t ∈ (range (3*u)).filter (fun t => 3 ∣ t)
      refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right 3 t⟩
      have htl : t < u := mem_range.mp ht
      omega
    · intro a _ b _ hab
      change 3*a = 3*b at hab
      omega
    · intro t ht
      obtain ⟨hlt, z, hz⟩ := mem_filter.mp ht
      refine ⟨z, mem_range.mpr ?_, hz.symm⟩
      have h := mem_range.mp hlt
      omega
    · intro t _
      exact (tri_scale m u t hu).symm
  have hsplit := sum_filter_add_sum_filter_not (range (3*u))
    (fun t => 3 ∣ t) (triFourierNorm m (3*u))
  rw [← hmul] at hsplit
  have hsmall := sum_erase_add (range u) (triFourierNorm m u)
    (mem_range.mpr hu : (0 : ℕ) ∈ range u)
  have hbig := sum_erase_add (range (3*u)) (triFourierNorm m (3*u))
    (mem_range.mpr (by omega) : (0 : ℕ) ∈ range (3*u))
  have hz := tri_scale m u 0 hu
  simp only [mul_zero] at hz
  linarith

private lemma tri_three_arithmetic (m u : ℕ) (hu : 0 < u) :
    let d := m % (3*u)
    ((d : ℕ) : ℝ) * ((3*u-d : ℕ) : ℝ) -
      ((m % u : ℕ) : ℝ) * ((u - m % u : ℕ) : ℝ) =
      (2 * (u : ℝ)) * ((min d (min u (3*u-d)) : ℕ) : ℝ) := by
  dsimp only
  set d := m % (3*u) with hdDef
  have hd : d < 3*u := Nat.mod_lt _ (by omega)
  have he : m % u = d % u := by
    rw [hdDef, Nat.mod_mod_of_dvd _ (show u ∣ 3*u from dvd_mul_left u 3)]
  rw [he]
  by_cases hlt : d < u
  · rw [Nat.mod_eq_of_lt hlt, min_eq_left (show u ≤ 3*u-d by omega),
      min_eq_left hlt.le, Nat.cast_sub hd.le, Nat.cast_sub hlt.le]
    push_cast
    ring
  · by_cases hmid : d < 2*u
    · have hdu : u ≤ d := by omega
      have hd' : d % u = d-u := by
        rw [Nat.mod_eq_sub_mod hdu, Nat.mod_eq_of_lt (by omega)]
      rw [hd', min_eq_left (show u ≤ 3*u-d by omega), min_eq_right hdu]
      push_cast [Nat.cast_sub hd.le, Nat.cast_sub hdu, Nat.cast_sub (show d-u ≤ u by omega)]
      ring
    · have hdu : u ≤ d := by omega
      have hd' : d % u = d-2*u := by
        rw [Nat.mod_eq_sub_mod hdu, Nat.mod_eq_sub_mod (show u ≤ d-u by omega)]
        have h : d-u-u = d-2*u := by omega
        rw [h, Nat.mod_eq_of_lt (by omega)]
      rw [hd', min_eq_right (show 3*u-d ≤ u by omega),
        min_eq_right (show 3*u-d ≤ d by omega)]
      push_cast [Nat.cast_sub hd.le, Nat.cast_sub (show 2*u ≤ d by omega),
        Nat.cast_sub (show d-2*u ≤ u by omega)]
      ring

theorem tri_primitive_mass (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (∑ t ∈ (Finset.range (3^r)).filter (fun t => ¬ 3 ∣ t), triFourierNorm m (3^r) t) =
      (2 * (3^(r-1) : ℕ) : ℝ) *
        (min (m % 3^r) (min (3^(r-1)) (3^r - m % 3^r)) : ℕ) / (m : ℝ) := by
  have hp : (3 : ℕ)^r = 3 * 3^(r-1) := by
    have hs : r-1+1 = r := by omega
    simpa [hs, mul_comm] using (pow_succ (3 : ℕ) (r-1))
  let u := (3 : ℕ)^(r-1)
  have hu : 0 < u := by dsimp [u]; positivity
  change (∑ t ∈ (range (3^r)).filter (fun t => ¬ 3 ∣ t), triFourierNorm m (3^r) t) =
    (2 * (u : ℝ)) * (min (m % 3^r) (min u (3^r - m % 3^r)) : ℕ) / (m : ℝ)
  rw [hp]
  change (∑ t ∈ (range (3*u)).filter (fun t => ¬ 3 ∣ t), triFourierNorm m (3*u) t) = _
  rw [tri_strip m u hu, tri_nonzero_mass m (3*u) hm (by omega),
    tri_nonzero_mass m u hm (by omega), ← sub_div, tri_three_arithmetic m u hu]

#print axioms tri_primitive_mass

end Erdos406
