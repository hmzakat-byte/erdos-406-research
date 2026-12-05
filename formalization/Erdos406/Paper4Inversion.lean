import Erdos406.Paper4MassOrthogonality

/-! Finite Fourier inversion for the periodic clean-word indicator. -/

open Finset
open scoped BigOperators

namespace Erdos406

open Paper4MassAux

theorem clean4_fourier (k : ℕ) (s : ℤ) :
    (clean4 k s : ℂ) =
      (∑ t ∈ Finset.range (3^k),
        primitive k (t : ℤ) * cExp (3^k) (-(t : ℤ) * s)) /
      ((3^k : ℕ) : ℂ) := by
  let q := (3 : ℕ)^k
  have hq : 0 < q := by dsimp [q]; positivity
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let a₀ := (s % (q : ℤ)).toNat
  have hz : (a₀ : ℤ) = s % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))
  have ha₀ : a₀ < q := by
    have h : (a₀ : ℤ) < q := hz.trans_lt (Int.emod_lt_of_pos _ (by exact_mod_cast hq))
    exact_mod_cast h
  have hm : (a₀ : ZMod q) = (s : ZMod q) := by
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff', hz, Int.emod_emod]
  have hclean : clean4 k (a₀ : ℤ) = clean4 k s := by
    have h : (q : ℤ) = (3 : ℤ)^k := by simp [q]
    unfold clean4
    rw [← h, hz, Int.emod_emod]
  have hker (a : ℕ) (ha : a < q) :
      (∑ t ∈ range q, cExp q (((a : ℤ)-s) * (t : ℤ))) =
        if a = a₀ then (q : ℂ) else 0 := by
    rw [complete q hq]
    have he : (((a : ℤ)-s : ℤ) : ZMod q) = 0 ↔ a = a₀ := by
      simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, ← hm]
      constructor
      · intro h
        simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt ha₀] using
          congrArg ZMod.val h
      · rintro rfl
        rfl
    by_cases h : a = a₀
    · rw [if_pos (he.2 h), if_pos h]
    · rw [if_neg (mt he.1 h), if_neg h]
  change (clean4 k s : ℂ) =
    (∑ t ∈ range q, primitive k (t : ℤ) * cExp q (-(t : ℤ)*s)) / (q : ℂ)
  apply (eq_div_iff hqc).2
  symm
  calc
    (∑ t ∈ range q, primitive k (t : ℤ) * cExp q (-(t : ℤ)*s)) =
        ∑ t ∈ range q, ∑ a ∈ range q,
          (clean4 k (a : ℤ) : ℂ) * cExp q (((a : ℤ)-s) * (t : ℤ)) := by
      refine sum_congr rfl fun t _ => ?_
      change (∑ a ∈ range q, (clean4 k (a : ℤ) : ℂ) * cExp q ((t : ℤ)*(a : ℤ))) *
        cExp q (-(t : ℤ)*s) = _
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_assoc, ← cExp_add]
      congr 2
      ring
    _ = ∑ a ∈ range q, (clean4 k (a : ℤ) : ℂ) *
          ∑ t ∈ range q, cExp q (((a : ℤ)-s) * (t : ℤ)) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = ∑ a ∈ range q, if a = a₀ then (clean4 k (a : ℤ) : ℂ) * (q : ℂ) else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [hker a (mem_range.mp ha)]
      split_ifs <;> simp
    _ = (clean4 k s : ℂ) * (q : ℂ) := by
      rw [sum_ite_eq', if_pos (mem_range.mpr ha₀), hclean]

#print axioms clean4_fourier

end Erdos406
