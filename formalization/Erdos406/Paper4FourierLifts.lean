import Erdos406.Paper4LiftIndicators
import Erdos406.Paper4MassPrimitive

/-! Passing from one precision to the next at the nonprimitive frequencies. -/

open Finset
open scoped BigOperators

namespace Erdos406.Paper4TriangleAux

open Paper4MassAux

lemma exp_scale (q : ℕ) (x : ℤ) (hq : 0 < q) :
    cExp (q*3) (3*x) = cExp q x := by
  unfold cExp
  congr 1
  push_cast
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  <;> ring

lemma exp_period (q : ℕ) (x : ℤ) (hq : 0 < q) :
    cExp q ((q : ℤ)*x) = 1 := by
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold cExp
  convert Complex.exp_int_mul_two_pi_mul_I x using 1
  congr 1
  push_cast
  field_simp
  <;> ring

lemma exp_norm (q : ℕ) (x : ℤ) : ‖cExp q x‖ = 1 := by
  rw [cExp, Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

private lemma sum_blocks (q p : ℕ) (f : ℕ → ℂ) :
    (∑ a ∈ range (q*p), f a) =
      ∑ d ∈ range p, ∑ a ∈ range q, f (a+q*d) := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
      simp [add_comm]

lemma primitive_lift (k : ℕ) (t : ℤ) :
    primitive (k+1) (3*t) = 2 * primitive k t := by
  let q := (3 : ℕ)^k
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : (3 : ℕ)^(k+1) = q*3 := pow_succ _ _
  have hphase (a d : ℕ) :
      cExp (q*3) ((3*t) * ((a+q*d : ℕ) : ℤ)) = cExp q (t*(a : ℤ)) := by
    rw [show (3*t) * ((a+q*d : ℕ) : ℤ) =
      3 * (t*(a : ℤ) + (q : ℤ)*(t*(d : ℤ))) by push_cast; ring]
    rw [exp_scale q _ hq, cExp_add, exp_period q _ hq, mul_one]
  unfold primitive
  rw [hp, sum_blocks, sum_comm]
  simp_rw [hphase, ← sum_mul, ← Complex.ofReal_sum]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hcast (d : ℕ) : ((a+q*d : ℕ) : ℤ) = (a : ℤ) + (d : ℤ)*(3 : ℤ)^k := by
    dsimp [q]
    push_cast
    ring
  simp_rw [hcast]
  rw [quartic_clean_lift, Complex.ofReal_mul]
  push_cast
  ring

lemma primitive_zero (k : ℕ) : primitive k 0 = (2 : ℂ)^k := by
  induction k with
  | zero =>
      have hb : bad 0 0 := by
        intro j hj
        have h : j = 0 := by omega
        subst j
        decide
      simp [primitive, clean4, cExp_zero, hb]
  | succ k ih =>
      have h := primitive_lift k 0
      rw [mul_zero] at h
      rw [h, ih, pow_succ, mul_comm]

lemma tri_norm_at_zero (m q : ℕ) (hm : 1 ≤ m) :
    triFourierNorm m q 0 = (m : ℝ) := by
  change ‖amplitude q m 0‖^2 / (m : ℝ) = _
  rw [amplitude_zero, Complex.norm_natCast, pow_two]
  have h : (m : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel_right₀ _ h

lemma tri_norm_scale (m q t : ℕ) (hq : 0 < q) :
    triFourierNorm m (q*3) (3*t) = triFourierNorm m q t := by
  unfold triFourierNorm
  have hs : (∑ a ∈ range m, cExp (q*3) (((3*t : ℕ) : ℤ) * (a : ℤ))) =
      ∑ a ∈ range m, cExp q ((t : ℤ) * (a : ℤ)) := by
    refine sum_congr rfl fun a _ => ?_
    rw [show (((3*t : ℕ) : ℤ) * (a : ℤ)) = 3 * ((t : ℤ)*(a : ℤ)) by push_cast; ring,
      exp_scale q _ hq]
  rw [hs]

#print axioms primitive_lift
#print axioms primitive_zero
#print axioms tri_norm_scale

end Erdos406.Paper4TriangleAux
