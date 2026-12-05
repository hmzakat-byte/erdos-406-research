import Mathlib.Data.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The arithmetic step for prescribing both ends of a ternary power.
A bad scale has a short rational approximation to the scaled rotation.
Two successive bad scales must specify the same rational approximation
after scaling back. An irrational rotation therefore has arbitrarily
large scales where no such approximation exists. -/

namespace JointScales

def Bad (x : ℝ) (h : ℕ) : Prop :=
  ∃ a b : ℤ, 0 < b ∧ b ≤ 4 * (3 : ℤ)^h ∧
    40 * (3 : ℝ)^h * |(b : ℝ) * 3^h * x - a| ≤ 1

theorem adjacent (x : ℝ) (h : ℕ) (a b c d : ℤ)
    (hb : 0 < b) (hd : 0 < d)
    (hb' : b ≤ 4 * (3 : ℤ)^h)
    (hd' : d ≤ 4 * (3 : ℤ)^(h+1))
    (he : 40 * (3 : ℝ)^h * |(b : ℝ) * 3^h * x - a| ≤ 1)
    (hf : 40 * (3 : ℝ)^(h+1) * |(d : ℝ) * 3^(h+1) * x - c| ≤ 1) :
    3 * d * a = b * c := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hb₁ : (b : ℝ) ≤ 4 * (3 : ℝ)^h := by exact_mod_cast hb'
  have hd₁ : (d : ℝ) ≤ 4 * (3 : ℝ)^(h+1) := by exact_mod_cast hd'
  rw [pow_succ] at hd₁
  let e : ℝ := (b : ℝ) * 3^h * x - a
  let f : ℝ := (d : ℝ) * 3^(h+1) * x - c
  change 40 * (3 : ℝ)^h * |e| ≤ 1 at he
  change 40 * (3 : ℝ)^(h+1) * |f| ≤ 1 at hf
  rw [pow_succ] at hf
  have det : 3 * (d : ℝ) * a - b * (c : ℝ) = b * f - 3 * d * e := by
    dsimp [e, f]
    ring
  have bound : |3 * (d : ℝ) * a - b * (c : ℝ)| < 1 := by
    rw [det]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul, abs_mul (3 * (d : ℝ)), abs_of_pos hbr,
      abs_of_pos (show 0 < 3 * (d : ℝ) by positivity)]
    linarith only [he, hf, mul_le_mul_of_nonneg_right hb₁ (abs_nonneg f),
      mul_le_mul_of_nonneg_right hd₁ (abs_nonneg e)]
  have hi : |3 * d * a - b * c| < (1 : ℤ) := by exact_mod_cast bound
  rw [abs_lt] at hi
  omega

theorem arbitrarily_good (x : ℝ) (hx : Irrational x) (H : ℕ) :
    ∃ h ≥ H, ¬ Bad x h := by
  by_contra hnone
  have bad : ∀ n ≥ H, Bad x n := by
    intro n hn
    by_contra h
    exact hnone ⟨n, hn, h⟩
  obtain ⟨A, B, hB, hB', hE⟩ := bad H le_rfl
  let y : ℝ := (A : ℝ) / ((B : ℝ) * 3^H)
  have hxy : x ≠ y := by
    have h := (irrational_iff_ne_rational x).mp hx A (B * 3^H)
    push_cast at h
    exact h
  have chain : ∀ n ≥ H, ∃ a b : ℤ, 0 < b ∧ b ≤ 4 * (3 : ℤ)^n ∧
      40 * (3 : ℝ)^n * |(b : ℝ) * 3^n * x - a| ≤ 1 ∧
      (a : ℝ) = (b : ℝ) * 3^n * y := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨A, B, hB, hB', hE, ?_⟩
      have hBr : (0 : ℝ) < B := by exact_mod_cast hB
      exact (mul_div_cancel₀ (A : ℝ) (show (B : ℝ) * 3^H ≠ 0 by positivity)).symm
    | succ n hn ih =>
      obtain ⟨a, b, hb, hb', he, ha⟩ := ih
      obtain ⟨c, d, hd, hd', hf⟩ := bad (n+1) (Nat.le.step hn)
      refine ⟨c, d, hd, hd', hf, ?_⟩
      have det : 3 * (d : ℝ) * a = b * (c : ℝ) := by
        exact_mod_cast adjacent x n a b c d hb hd hb' hd' he hf
      apply mul_left_cancel₀ (show (b : ℝ) ≠ 0 by exact_mod_cast hb.ne')
      rw [← det, ha]
      ring
  have hpos : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / |x-y|) (show (1 : ℝ) < 3 by norm_num)
  let n := H + t
  have hlarge : 1 < (3 : ℝ)^n * |x-y| := by
    apply (div_lt_iff₀ hpos).mp
    exact ht.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left t H))
  obtain ⟨a, b, hb, _, he, ha⟩ := chain n (Nat.le_add_right H t)
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast (show (1 : ℤ) ≤ b by omega)
  have hm : (1 : ℝ) ≤ (b : ℝ) * 3^n :=
    one_le_mul_of_one_le_of_one_le hbr (one_le_pow₀ (by norm_num))
  rw [ha, ← mul_sub, abs_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one hm)] at he
  have hsmall : (3 : ℝ)^n * |x-y| ≤ 1 := calc
    (3 : ℝ)^n * |x-y| ≤ (40 * (3 : ℝ)^n) * ((b : ℝ) * 3^n * |x-y|) := by
      apply mul_le_mul _ _ hpos.le (by positivity)
      · linarith only [show 0 ≤ (3 : ℝ)^n by positivity]
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hpos.le
    _ ≤ 1 := he
  exact (not_lt_of_ge hsmall) hlarge

#print axioms adjacent
#print axioms arbitrarily_good

end JointScales
