import Erdos406.Paper4Inversion

/-! The exact Fourier expression for a sampled triangular average. -/

open Finset
open scoped BigOperators ComplexConjugate

namespace Erdos406

open Paper4MassAux

theorem triangle_fourier (k m : ℕ) (c : ℤ) :
    (triangleCleanTotal k m c : ℂ) =
      (∑ t ∈ Finset.range (3^k),
        primitive k (t : ℤ) * cExp (3^k) (-(t : ℤ) * c) *
          (triFourierNorm m (3^k) t : ℂ)) /
      ((3^k : ℕ) : ℂ) := by
  let q := (3 : ℕ)^k
  let F (a b t : ℕ) : ℂ :=
    primitive k (t : ℤ) * cExp q (-(t : ℤ) * (c+(a : ℤ)-(b : ℤ)))
  have hswap :
      (∑ a ∈ range m, ∑ b ∈ range m, ∑ t ∈ range q, F a b t) =
        ∑ t ∈ range q, ∑ a ∈ range m, ∑ b ∈ range m, F a b t := by
    calc
      _ = ∑ a ∈ range m, ∑ t ∈ range q, ∑ b ∈ range m, F a b t :=
        sum_congr rfl fun a _ => sum_comm
      _ = _ := sum_comm
  have hterm (t : ℕ) :
      (∑ a ∈ range m, ∑ b ∈ range m, F a b t) =
        primitive k (t : ℤ) * cExp q (-(t : ℤ) * c) *
          ((‖amplitude q m t‖^2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    unfold amplitude
    rw [map_sum, sum_mul]
    simp only [mul_sum, cExp_conj]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    dsimp [F]
    rw [show -(t : ℤ) * (c + (a : ℤ) - (b : ℤ)) =
      -(t : ℤ)*c + (-( (t : ℤ)*(a : ℤ)) ) + (t : ℤ)*(b : ℤ) by ring]
    rw [cExp_add, cExp_add]
    ring
  calc
    (triangleCleanTotal k m c : ℂ) =
        ((∑ a ∈ range m, ∑ b ∈ range m, ∑ t ∈ range q, F a b t) / (q : ℂ)) /
          (m : ℂ) := by
      simp only [triangleCleanTotal, Complex.ofReal_div,
        Complex.ofReal_sum, Complex.ofReal_natCast]
      simp_rw [clean4_fourier, ← sum_div]
      rfl
    _ = (∑ t ∈ range q, (∑ a ∈ range m, ∑ b ∈ range m, F a b t) / (m : ℂ)) /
        (q : ℂ) := by
      rw [hswap, ← sum_div, div_div, div_div, mul_comm (q : ℂ) (m : ℂ)]
    _ = _ := by
      simp_rw [hterm]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      change (primitive k (t : ℤ) * cExp q (-(t : ℤ) * c) *
        ((‖amplitude q m t‖^2 : ℝ) : ℂ)) / (m : ℂ) =
        primitive k (t : ℤ) * cExp q (-(t : ℤ) * c) *
          ((‖amplitude q m t‖^2 / (m : ℝ) : ℝ) : ℂ)
      simp only [Complex.ofReal_div, Complex.ofReal_natCast, mul_div_assoc]

#print axioms triangle_fourier

end Erdos406
