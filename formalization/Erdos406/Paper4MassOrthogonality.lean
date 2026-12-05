import Erdos406.Definitions
import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Norm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Elementary character orthogonality for the triangular weights in Paper 4. -/

open Finset
open scoped BigOperators ComplexConjugate

namespace Erdos406.Paper4MassAux

noncomputable def amplitude (q d t : ℕ) : ℂ :=
  ∑ a ∈ range d, cExp q ((t : ℤ) * (a : ℤ))

lemma cExp_add (q : ℕ) (x y : ℤ) : cExp q (x+y) = cExp q x * cExp q y := by
  simp only [cExp, ← Complex.exp_add, Int.cast_add]
  congr 1
  ring

lemma cExp_conj (q : ℕ) (x : ℤ) : conj (cExp q x) = cExp q (-x) := by
  simp only [cExp, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
    map_intCast, map_natCast, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  congr 1
  ring

lemma cExp_zero (q : ℕ) : cExp q 0 = 1 := by simp [cExp]

lemma complete (q : ℕ) (hq : 0 < q) (b : ℤ) :
    (∑ t ∈ range q, cExp q (b * (t : ℤ))) =
      if (b : ZMod q) = 0 then (q : ℂ) else 0 := by
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hA : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero
  have heq (x : ℤ) : cExp q x = 1 ↔ (q : ℤ) ∣ x := by
    rw [cExp, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hh := (div_eq_iff hqc).mp hz
      have hh' : (x : ℂ) = (q : ℂ) * (z : ℂ) := by
        apply mul_left_cancel₀ hA
        rw [hh]
        ring
      exact_mod_cast hh'
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      push_cast
      apply (div_eq_iff hqc).2
      ring
  have hp (t : ℕ) : cExp q (b * (t : ℤ)) = cExp q b ^ t := by
    induction t with
    | zero => simp [cExp_zero]
    | succ t ih => rw [Int.natCast_succ, mul_add, mul_one, cExp_add, ih, pow_succ]
  have hpq : cExp q b ^ q = 1 := by
    rw [← hp, heq]
    exact dvd_mul_left _ _
  simp_rw [hp]
  by_cases h : (b : ZMod q) = 0
  · have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd b q).1 h
    rw [if_pos h]
    simp [(heq b).2 hd]
  · have hn : cExp q b ≠ 1 :=
      fun h' => h ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).2 ((heq b).1 h'))
    rw [if_neg h, geom_sum_eq hn q, hpq, sub_self, zero_div]

lemma amplitude_zero (q d : ℕ) : amplitude q d 0 = (d : ℂ) := by
  simp [amplitude, cExp_zero]

lemma amplitude_reduce (q m t : ℕ) (hq : 0 < q) (ht : t < q) (ht0 : t ≠ 0) :
    amplitude q m t = amplitude q (m % q) t := by
  have htZ : ((t : ℤ) : ZMod q) ≠ 0 := by
    simp only [Int.cast_natCast, ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact fun hd => (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd)) ht
  have hper : amplitude q q t = 0 := by
    exact (complete q hq (t : ℤ)).trans (if_neg htZ)
  have hstep (n : ℕ) : amplitude q (n + q) t = amplitude q n t := by
    simp only [amplitude, sum_range_add, Int.natCast_add, mul_add, cExp_add]
    rw [← mul_sum]
    change amplitude q n t + cExp q ((t : ℤ) * (n : ℤ)) * amplitude q q t =
      amplitude q n t
    simp [hper]
  have hiter (u : ℕ) : amplitude q ((m % q) + u*q) t = amplitude q (m % q) t := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hstep, ih]
  calc
    amplitude q m t = amplitude q (m % q + (m/q)*q) t := by
      rw [mul_comm (m/q) q, Nat.mod_add_div]
    _ = amplitude q (m % q) t := hiter (m/q)

lemma complete_energy (q d : ℕ) (hq : 0 < q) (hd : d ≤ q) :
    (∑ t ∈ range q, ‖amplitude q d t‖^2) = (q : ℝ) * (d : ℝ) := by
  have hchar (a b : ℕ) (ha : a < d) (hb : b < d) :
      (∑ t ∈ range q, cExp q ((a-(b : ℤ)) * (t : ℤ))) =
        if a = b then (q : ℂ) else 0 := by
    rw [complete q hq]
    have he : (((a : ℤ) - (b : ℤ) : ℤ) : ZMod q) = 0 ↔ a = b := by
      simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero]
      constructor
      · intro h
        simpa only [ZMod.val_natCast_of_lt (ha.trans_le hd),
          ZMod.val_natCast_of_lt (hb.trans_le hd)] using congrArg ZMod.val h
      · intro h
        rw [h]
    by_cases hab : a = b
    · rw [if_pos (he.2 hab), if_pos hab]
    · rw [if_neg (mt he.1 hab), if_neg hab]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  calc
    (∑ t ∈ range q, ((‖amplitude q d t‖^2 : ℝ) : ℂ)) =
        ∑ t ∈ range q, ∑ a ∈ range d, ∑ b ∈ range d,
          cExp q ((a-(b : ℤ)) * (t : ℤ)) := by
      refine sum_congr rfl fun t _ => ?_
      rw [Complex.sq_norm, ← Complex.mul_conj]
      unfold amplitude
      rw [map_sum, sum_mul]
      simp_rw [mul_sum, cExp_conj, ← cExp_add]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      congr 1
      ring
    _ = ∑ a ∈ range d, ∑ b ∈ range d, ∑ t ∈ range q,
          cExp q ((a-(b : ℤ)) * (t : ℤ)) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    _ = (q : ℂ) * (d : ℂ) := by
      have hterms :
          (∑ a ∈ range d, ∑ b ∈ range d, ∑ t ∈ range q,
              cExp q ((a-(b : ℤ)) * (t : ℤ))) =
            ∑ a ∈ range d, ∑ b ∈ range d, if a = b then (q : ℂ) else 0 := by
        exact sum_congr rfl fun a ha => sum_congr rfl fun b hb =>
          hchar a b (mem_range.mp ha) (mem_range.mp hb)
      rw [hterms]
      have hd' (a : ℕ) (ha : a ∈ range d) :
          (∑ b ∈ range d, if a = b then (q : ℂ) else 0) = (q : ℂ) := by
        simp [ha]
      rw [sum_congr rfl hd']
      simp [mul_comm]

#print axioms complete
#print axioms amplitude_reduce
#print axioms complete_energy

end Erdos406.Paper4MassAux
