import Erdos406.Paper2Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos406.Paper2

/-- The two branches of the cost after the moment step, §04-balanced-count. -/
theorem moment_cost (h d : ℕ) (hhd : 2 * d ≤ h) :
    let l := min d (h - 2 * d)
    let f := h - 3 * d
    U ^ l * Z ^ (d - l) * T ^ (d + l) * A ^ f =
      max (J ^ h * rho ^ d) (A ^ h * tau ^ d) := by
  have eqJ3 : J ^ 3 * rho = U * T ^ 2 := by norm_num [J, rho, U, T, Z]
  have eqJ2 : J ^ 2 * rho = Z * T := by norm_num [J, rho, U, T, Z]
  have eqA3 : A ^ 3 * tau = U * T ^ 2 := by norm_num [A, tau, U, T]
  by_cases small : h ≤ 3 * d
  · let e := h - 2 * d
    let s := d - e
    have hed : e ≤ d := by dsimp [e]; omega
    have hsplit : h = 3 * e + 2 * s := by dsimp [s, e]; omega
    have dsplit : d = e + s := by dsimp [s]; omega
    have dl : d + e = 2 * e + s := by omega
    have fzero : h - 3 * d = 0 := by omega
    have eqLeft : J ^ h * rho ^ d = (U * T ^ 2) ^ e * (Z * T) ^ s := by
      calc
        _ = (J ^ 3 * rho) ^ e * (J ^ 2 * rho) ^ s := by
          rw [hsplit, dsplit]
          simp only [pow_add, pow_mul, mul_pow]
          ring
        _ = _ := by rw [eqJ3, eqJ2]
    have eqRight : A ^ h * tau ^ d = (U * T ^ 2) ^ e * (A ^ 2 * tau) ^ s := by
      calc
        _ = (A ^ 3 * tau) ^ e * (A ^ 2 * tau) ^ s := by
          rw [hsplit, dsplit]
          simp only [pow_add, pow_mul, mul_pow]
          ring
        _ = _ := by rw [eqA3]
    have branch : A ^ h * tau ^ d ≤ J ^ h * rho ^ d := by
      rw [eqLeft, eqRight]
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀
          (by norm_num [A, tau, U, T]) (by norm_num [A, tau, U, T, Z]) s
      · exact pow_nonneg (by norm_num [U, T]) _
    change U ^ min d e * Z ^ (d - min d e) * T ^ (d + min d e) * A ^ (h - 3 * d) = _
    rw [min_eq_right hed, fzero, pow_zero, mul_one, max_eq_left branch, eqLeft]
    change U ^ e * Z ^ s * T ^ (d + e) = _
    rw [dl]
    simp only [pow_add, pow_mul, mul_pow]
    ring
  · let s := h - 3 * d
    have hsplit : h = 3 * d + s := by dsimp [s]; omega
    have hle : d ≤ h - 2 * d := by omega
    have eqLeft : J ^ h * rho ^ d = (U * T ^ 2) ^ d * J ^ s := by
      calc
        _ = (J ^ 3 * rho) ^ d * J ^ s := by
          rw [hsplit]
          simp only [pow_add, pow_mul, mul_pow]
          ring
        _ = _ := by rw [eqJ3]
    have eqRight : A ^ h * tau ^ d = (U * T ^ 2) ^ d * A ^ s := by
      calc
        _ = (A ^ 3 * tau) ^ d * A ^ s := by
          rw [hsplit]
          simp only [pow_add, pow_mul, mul_pow]
          ring
        _ = _ := by rw [eqA3]
    have branch : J ^ h * rho ^ d ≤ A ^ h * tau ^ d := by
      rw [eqLeft, eqRight]
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ (by norm_num [J, U, T, Z]) (by norm_num [A, J, U, T, Z]) s
      · exact pow_nonneg (by norm_num [U, T]) _
    change U ^ min d (h - 2 * d) * Z ^ (d - min d (h - 2 * d)) *
      T ^ (d + min d (h - 2 * d)) * A ^ s = _
    rw [min_eq_left hle, Nat.sub_self, pow_zero, mul_one, max_eq_right branch, eqRight,
      show d + d = 2 * d by omega]
    simp only [pow_mul, mul_pow]

#print axioms moment_cost

end Erdos406.Paper2
