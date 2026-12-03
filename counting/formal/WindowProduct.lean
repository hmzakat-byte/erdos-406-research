import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
In the half split, n free low trits and b prescribed high trits of
the high word share denominator 3^(b+n).  The offset z includes the
prescribed part. The resulting magnitude uses denominators starting
at 3^(b+1), even though the number of free trits is only n.
-/
namespace Erdos406.Window
open Finset
noncomputable section

/-- Sum over all assignments to n trit positions, with each trit 0 or 1. -/
def digits (χ : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, z => χ z
  | n+1, z => digits χ n z + digits χ n (z + 3^n)

theorem split (χ : ℕ → ℂ) (h : ∀ x y, χ (x+y) = χ x * χ y) (n z : ℕ) :
    digits χ n z = χ z * ∏ i ∈ range n, (1 + χ (3^i)) := by
  induction n generalizing z with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits, ih, ih, h, prod_range_succ]
    ring

def unit (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem unit_add (x y : ℝ) : unit (x+y) = unit x * unit y := by
  simp [unit, add_mul, Complex.exp_add]

theorem pair (x : ℝ) : ‖1 + unit (2*x)‖ = 2 * |Real.cos x| := by
  have h : unit (-x) + unit x = ((2 * Real.cos x : ℝ) : ℂ) := by
    unfold unit
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp
    ring
  have g : unit (-x) * (1 + unit (2*x)) = ((2 * Real.cos x : ℝ) : ℂ) := by
    rw [mul_add, mul_one, ← unit_add, show -x + 2*x = x by ring, h]
  have e := congrArg norm g
  rw [norm_mul, show ‖unit (-x)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul] at e
  simpa [-Complex.ofReal_cos, abs_mul] using e

def phase (y : ℝ) (m : ℕ) (z : ℕ) : ℂ :=
  unit (2 * (Real.pi * y * (z : ℝ) / 3^m))

/-- Exact truncation identity. The high prescribed digits may be any
offset, including z = 3^n times an arbitrary b-trit word. -/
theorem window_product (y : ℝ) (b n z : ℕ) :
    ‖digits (phase y (b+n)) n z‖ =
      ∏ i ∈ range n, (2 * |Real.cos (Real.pi * y / 3^(b+1+i))|) := by
  have h : ∀ x t, phase y (b+n) (x+t) = phase y (b+n) x * phase y (b+n) t := by
    intro x t
    unfold phase
    rw [← unit_add, Nat.cast_add, mul_add, add_div, mul_add]
  rw [split _ h, norm_mul, show ‖phase y (b+n) z‖ = 1 from
        Complex.norm_exp_ofReal_mul_I _, one_mul, norm_prod]
  rw [← prod_range_reflect (fun i => 2 * |Real.cos (Real.pi * y / 3^(b+1+i))|) n]
  refine prod_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  have hn : b+n = (b+1+(n-1-i))+i := by omega
  unfold phase
  rw [pair, Nat.cast_pow, Nat.cast_ofNat]
  have he : Real.pi * y * 3^i / 3^(b+n) = Real.pi * y / 3^(b+1+(n-1-i)) := by
    rw [hn, pow_add (3 : ℝ) (b+1+(n-1-i)) i]
    field_simp
  rw [he]

#print axioms window_product
end
end Erdos406.Window
