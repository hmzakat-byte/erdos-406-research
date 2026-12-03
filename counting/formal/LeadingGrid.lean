import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The small-grid step in leadnew.md. The bound on linear forms is a
hypothesis, as are the sup and energy bounds for the leading coefficients.
In the application α = log₃ 2, μ = 4.12, q = 3^j, ε = N^(-1+ξ).
No transcendence estimate or global counting theorem is asserted here.
-/
namespace Erdos406.LeadingGrid
open Finset
noncomputable section

def LowerBound (α C μ : ℝ) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ m : ℤ, C ≤ |(n : ℝ)| ^ μ * |(n : ℝ) * α - m|

def Near (α : ℝ) (q : ℕ) (ε : ℝ) (t : ℤ) : Prop :=
  ∃ m : ℤ, |2 * (q : ℝ) * t * α - m| ≤ q * ε

def gap (C μ : ℝ) (q : ℕ) (ε : ℝ) : ℝ :=
  (C / (2 * q * ε)) ^ μ⁻¹ / (2 * q)

theorem gap_pos {C μ ε : ℝ} {q : ℕ}
    (hc : 0 < C) (hq : 0 < q) (he : 0 < ε) :
    0 < gap C μ q ε := by
  unfold gap
  positivity

/-- A near hit for both frequencies produces a small linear form at
the nonzero integer 2q(t-u). -/
theorem separation {α C μ ε : ℝ} {q : ℕ} {t u : ℤ}
    (h : LowerBound α C μ) (hc : 0 < C) (hm : 0 < μ)
    (hq : 0 < q) (he : 0 < ε)
    (ht : Near α q ε t) (hu : Near α q ε u) (hne : t ≠ u) :
    gap C μ q ε ≤ |(t : ℝ) - u| := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hu
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hn : (2 : ℤ) * q * (t-u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (by exact_mod_cast hq.ne')) (sub_ne_zero.mpr hne)
  have lo := h _ hn (a-b)
  push_cast at lo
  rw [abs_mul (2 * (q : ℝ)), abs_of_pos (show (0 : ℝ) < 2 * q by positivity)] at lo
  have hi : |2 * (q : ℝ) * ((t : ℝ) - u) * α - ((a : ℝ) - b)| ≤ 2 * q * ε := by
    rw [show 2 * (q : ℝ) * ((t : ℝ) - u) * α - ((a : ℝ) - b) =
          (2 * q * (t : ℝ) * α - a) - (2 * q * (u : ℝ) * α - b) by ring]
    exact (abs_sub _ _).trans ((add_le_add ha hb).trans (by linarith))
  have H : C / (2 * q * ε) ≤ (2 * q * |(t : ℝ) - u|) ^ μ :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q * ε)).mpr
      (lo.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
  unfold gap
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
  have hpow := Real.rpow_le_rpow (by positivity) H (inv_nonneg.mpr hm.le)
  rw [Real.rpow_rpow_inv (by positivity) hm.ne', mul_comm (2 * (q : ℝ)) |(t : ℝ) - u|] at hpow
  exact hpow

/-- Pack real-separated integers by sending t to floor((t+M)/g). -/
theorem pack {M : ℕ} {s : Finset ℤ} {g : ℝ}
    (hg : 0 < g) (box : ∀ t ∈ s, |t| < (M : ℤ))
    (sep : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → g ≤ |(t : ℝ) - u|) :
    (s.card : ℝ) ≤ 1 + 2 * M / g := by
  let f (t : ℤ) : ℤ := ⌊((t : ℝ) + M) / g⌋
  let k : ℤ := ⌊2 * (M : ℝ) / g⌋
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  have maps : Set.MapsTo f (↑s : Set ℤ) (↑(Icc 0 k) : Set ℤ) := by
    intro t ht
    have hh : |(t : ℝ)| < (M : ℝ) := by exact_mod_cast box t ht
    obtain ⟨low,high⟩ := abs_lt.mp hh
    exact mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hg.le),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hg.le)⟩
  have inj : Set.InjOn f (↑s : Set ℤ) := by
    intro t ht u hu eq
    by_contra ne
    apply (not_lt_of_ge (sep t ht u hu ne))
    have lt1 : ((t : ℝ)+M)/g < ((f t : ℤ) : ℝ)+1 := Int.lt_floor_add_one _
    have lt2 : ((u : ℝ)+M)/g < ((f u : ℤ) : ℝ)+1 := Int.lt_floor_add_one _
    have le1 : ((f t : ℤ) : ℝ) ≤ ((t : ℝ)+M)/g := Int.floor_le _
    have le2 : ((f u : ℤ) : ℝ) ≤ ((u : ℝ)+M)/g := Int.floor_le _
    rw [eq] at lt1 le1
    rw [div_lt_iff₀ hg] at lt1 lt2
    rw [le_div_iff₀ hg] at le1 le2
    exact abs_sub_lt_iff.mpr ⟨by linarith,by linarith⟩
  have bound := card_le_card_of_injOn f maps inj
  rw [Int.card_Icc,sub_zero] at bound
  have hi : (s.card : ℤ) ≤ k+1 := by omega
  have hi' : (s.card : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hi
  have lk : (k : ℝ) ≤ 2 * (M : ℝ) / g := Int.floor_le _
  linarith

theorem count_near {α C μ ε : ℝ} {q M : ℕ} {s : Finset ℤ}
    (h : LowerBound α C μ) (hc : 0 < C) (hm : 0 < μ)
    (hq : 0 < q) (he : 0 < ε)
    (box : ∀ t ∈ s, |t| < (M : ℤ))
    (near : ∀ t ∈ s, Near α q ε t) (many : 2 ≤ s.card) :
    (s.card : ℝ) ≤ min (2 * (M : ℝ)) (4 * M / gap C μ q ε) := by
  refine le_min ?_ ?_
  · have sub : s ⊆ Ico (-(M : ℤ)) M := by
      intro t ht
      obtain ⟨a,b⟩ := abs_lt.mp (box t ht)
      exact mem_Ico.mpr ⟨a.le,b⟩
    have hh := card_le_card sub
    rw [Int.card_Ico] at hh
    have : s.card ≤ 2 * M := by omega
    exact_mod_cast this
  · have hp := pack (gap_pos (μ := μ) hc hq he) box
        (fun t ht u hu ne => separation h hc hm hq he (near t ht) (near u hu) ne)
    have many' : (2 : ℝ) ≤ s.card := by exact_mod_cast many
    rw [show 4 * (M : ℝ) / gap C μ q ε = 2 * (2 * M / gap C μ q ε) by ring]
    linarith

/-- The exceptional leading frequencies cost one supremum plus an energy
term with the minimum of the trivial count and the Diophantine count. -/
theorem weighted_near {α C μ ε B E : ℝ} {q M : ℕ} {s : Finset ℤ}
    (h : LowerBound α C μ) (hc : 0 < C) (hm : 0 < μ)
    (hq : 0 < q) (he : 0 < ε)
    (box : ∀ t ∈ s, |t| < (M : ℤ)) (near : ∀ t ∈ s, Near α q ε t)
    (w : ℤ → ℝ) (hb : 0 ≤ B) (hw : ∀ t ∈ s, w t ≤ B)
    (energy : ∑ t ∈ s, w t ^ 2 ≤ E) :
    ∑ t ∈ s, w t ≤ B + Real.sqrt (min (2 * (M : ℝ)) (4 * M / gap C μ q ε) * E) := by
  by_cases many : 2 ≤ s.card
  · have hh := count_near h hc hm hq he box near many
    have en : 0 ≤ E := (sum_nonneg (fun t _ => sq_nonneg (w t))).trans energy
    have cs : (∑ t ∈ s, w t)^2 ≤ (s.card : ℝ) * ∑ t ∈ s, w t^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) w
    have main := Real.le_sqrt_of_sq_le (cs.trans
      ((mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hh en)))
    exact main.trans (le_add_of_nonneg_left hb)
  · have small : (s.card : ℝ) ≤ 1 := by exact_mod_cast (show s.card ≤ 1 by omega)
    have a := sum_le_card_nsmul s w B hw
    rw [nsmul_eq_mul] at a
    exact (a.trans (by simpa using mul_le_mul_of_nonneg_right small hb)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))

#print axioms gap_pos
#print axioms separation
#print axioms pack
#print axioms count_near
#print axioms weighted_near

end
end Erdos406.LeadingGrid
