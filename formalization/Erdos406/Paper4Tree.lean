import Erdos406.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos406

theorem quartic_weight_tree (hWeight : weightBound)
    (sel : List Bool → Fin 2 → Fin 3)
    (hd : ∀ p, sel p 0 ≠ sel p 1) (k : ℕ) (p : List Bool) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    weightedTree sel k p x ≤ (2 * quadRho) ^ k * f4 x := by
  induction k generalizing p x with
  | zero =>
      simp only [weightedTree, pow_zero, one_mul]
      let u := min x (1 - x)
      have hu : 0 ≤ u := le_min hx.1 (sub_nonneg.mpr hx.2)
      have hu_half : u ≤ 1 / 2 := by
        have hleft : u ≤ x := min_le_left x (1 - x)
        have hright : u ≤ 1 - x := min_le_right x (1 - x)
        linarith
      have hu_sq : u ^ 2 ≤ u / 2 := by
        nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu_half)]
      have hu_cube : u ^ 3 ≤ u / 4 := by
        nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu_half), hu_sq]
      have hu_four : 0 ≤ u ^ 4 := by positivity
      change 1 ≤ 1 + (8159 / 10000 : ℝ) * u - (6796 / 10000 : ℝ) * u ^ 2 -
        (2699 / 10000 : ℝ) * u ^ 3 + (1321 / 10000 : ℝ) * u ^ 4
      nlinarith only [hu, hu_sq, hu_cube, hu_four]
  | succ k ih =>
      have child_mem (d : Fin 3) : child x d ∈ Set.Icc (0 : ℝ) 1 := by
        have hd₀ : 0 ≤ (d.val : ℝ) := by positivity
        have hd₂ : (d.val : ℝ) ≤ 2 := by
          have hd₃ : d.val < 3 := d.isLt
          exact_mod_cast (show d.val ≤ 2 by omega)
        change 0 ≤ child x d ∧ child x d ≤ 1
        unfold child
        constructor <;> linarith [hx.1, hx.2]
      have bound_left := ih (false :: p) (child x (sel p 0)) (child_mem (sel p 0))
      have bound_right := ih (true :: p) (child x (sel p 1)) (child_mem (sel p 1))
      have rho_nonneg : 0 ≤ 2 * quadRho := by norm_num [quadRho]
      calc
        weightedTree sel (k + 1) p x ≤
            |Real.cos (Real.pi * child x (sel p 0))| *
              ((2 * quadRho) ^ k * f4 (child x (sel p 0))) +
            |Real.cos (Real.pi * child x (sel p 1))| *
              ((2 * quadRho) ^ k * f4 (child x (sel p 1))) := by
                simp only [weightedTree]
                exact add_le_add (mul_le_mul_of_nonneg_left bound_left (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left bound_right (abs_nonneg _))
        _ = (2 * quadRho) ^ k *
            (|Real.cos (Real.pi * child x (sel p 0))| * f4 (child x (sel p 0)) +
            |Real.cos (Real.pi * child x (sel p 1))| * f4 (child x (sel p 1))) := by ring
        _ ≤ (2 * quadRho) ^ k * (2 * quadRho * f4 x) :=
          mul_le_mul_of_nonneg_left (hWeight x hx (sel p 0) (sel p 1) (hd p))
            (pow_nonneg rho_nonneg k)
        _ = (2 * quadRho) ^ (k + 1) * f4 x := by rw [pow_succ]; ring

end Erdos406

#print axioms Erdos406.quartic_weight_tree
