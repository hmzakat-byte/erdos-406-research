import Erdos406.JointScales
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp

/-! Covering the circle along a tail class at a good scale. -/

namespace Erdos406

/-- A reduced rational rotation visits each residue once in a denominator period.
Here we use the existence of a visit with the indicated integer lift. -/
private theorem grid_index (q : ℚ) (m : ℤ) :
    ∃ j : ℕ, j < q.den ∧ ∃ z : ℤ,
      (j : ℤ) * q.num = m + (q.den : ℤ) * z := by
  have hp : (0 : ℤ) < q.den := by exact_mod_cast q.pos
  have hg : Int.gcd q.num q.den = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]
    exact q.reduced
  have hb := Int.gcd_eq_gcd_ab q.num q.den
  rw [hg, Nat.cast_one] at hb
  let v := m * Int.gcdA q.num q.den
  have hv := Int.emod_nonneg v hp.ne'
  refine ⟨(v % q.den).toNat, (Int.toNat_lt hv).mpr (Int.emod_lt_of_pos v hp),
    -m * Int.gcdB q.num q.den - (v / q.den) * q.num, ?_⟩
  rw [Int.toNat_of_nonneg hv]
  have hd := Int.emod_add_ediv v q.den
  have h₁ := congrArg (fun t : ℤ => t * m) hb
  have h₂ := congrArg (fun t : ℤ => t * q.num) hd
  dsimp only [v] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

/-- Lift the first point of the rational grid at or above the chosen real target. -/
private theorem rational_grid (q : ℚ) (t : ℝ) :
    ∃ j : ℕ, j < q.den ∧ ∃ z : ℤ,
      t ≤ (j : ℝ) * (q : ℝ) - z ∧
      (j : ℝ) * (q : ℝ) - z < t + 1 / (q.den : ℝ) := by
  have hp : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  let m := ⌈t * (q.den : ℝ)⌉
  obtain ⟨j, hj, z, hz⟩ := grid_index q m
  have hr : (j : ℝ) * q.num = (m : ℝ) + (q.den : ℝ) * z := by
    exact_mod_cast hz
  have he : (j : ℝ) * (q : ℝ) - z = (m : ℝ) / q.den := by
    rw [Rat.cast_def, ← mul_div_assoc, hr, add_div, mul_comm (q.den : ℝ),
      mul_div_cancel_right₀ _ hp.ne', add_sub_cancel_right]
  refine ⟨j, hj, z, ?_⟩
  rw [he]
  refine ⟨(le_div_iff₀ hp).mpr (Int.le_ceil _), (div_lt_iff₀ hp).mpr ?_⟩
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  exact Int.ceil_lt_add_one _

/-- Dirichlet gives a reduced fraction. Goodness forces its denominator above
four times the tail period, even after reducing the fraction. -/
private theorem good_approx (x : ℝ) (h : ℕ) (hg : ¬ JointScales.Bad x h) :
    ∃ q : ℚ, 4 * 3^h < q.den ∧ q.den ≤ 40 * 3^h ∧
      |(3 : ℝ)^h * x - (q : ℝ)| * q.den ≤ 1 / (40 * (3 : ℝ)^h) := by
  obtain ⟨q, ha, hb⟩ := Real.exists_rat_abs_sub_le_and_den_le
    ((3 : ℝ)^h * x) (n := 40 * 3^h) (by positivity)
  have hp : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hs : 0 < 40 * (3 : ℝ)^h := by positivity
  push_cast at ha
  rw [← div_div, le_div_iff₀ hp] at ha
  have he := ha.trans (one_div_le_one_div_of_le hs (le_add_of_nonneg_right zero_le_one))
  refine ⟨q, ?_, hb, he⟩
  by_contra! hsmall
  apply hg
  refine ⟨q.num, q.den, by exact_mod_cast q.pos, by exact_mod_cast hsmall, ?_⟩
  rw [← abs_of_pos hp, ← abs_mul, sub_mul, Rat.cast_def, div_mul_cancel₀ _ hp.ne',
    mul_comm ((3 : ℝ)^h * x), ← mul_assoc] at he
  rw [le_div_iff₀ hs, mul_comm] at he
  rw [Int.cast_natCast]
  exact he

/-- At every good scale, every translate of the rotation by the tail period
meets every half-open arc wider than three tenths of the reciprocal period. -/
theorem good_grid (x y l u : ℝ) (h : ℕ) (hg : ¬ JointScales.Bad x h)
    (hw : 3 / (10 * (3 : ℝ)^h) < u - l) :
    ∃ j : ℕ, j < 40 * 3^h ∧ ∃ z : ℤ, l ≤ y + (j : ℝ) * 3^h * x - z ∧
      y + (j : ℝ) * 3^h * x - z < u := by
  obtain ⟨q, hlarge, hsmall, herror⟩ := good_approx x h hg
  obtain ⟨j, hj, z, hlo, hhi⟩ :=
    rational_grid q (l - y + 1 / (40 * (3 : ℝ)^h))
  have hj' : (j : ℝ) ≤ q.den := by exact_mod_cast hj.le
  have hlarge' : 4 * (3 : ℝ)^h ≤ q.den := by exact_mod_cast hlarge.le
  have hstep := one_div_le_one_div_of_le (by positivity) hlarge'
  have herror' := (mul_le_mul_of_nonneg_left hj'
    (abs_nonneg ((3 : ℝ)^h * x - (q : ℝ)))).trans herror
  rw [← abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j), ← abs_mul, abs_le] at herror'
  have htotal : 1 / (4 * (3 : ℝ)^h) + 2 * (1 / (40 * (3 : ℝ)^h)) =
      3 / (10 * (3 : ℝ)^h) := by
    field_simp
    ring
  refine ⟨j, hj.trans_le hsmall, z, ?_, ?_⟩
  · linarith only [hlo, herror'.1]
  · linarith only [hhi, herror'.2, hstep, htotal, hw]

#print axioms good_grid

end Erdos406
