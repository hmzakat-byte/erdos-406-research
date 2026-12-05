import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

namespace Erdos406

/-- At most two partial blocks and one full block per bad point are lost. -/
theorem aligned_block_from_loss (bad : ℕ → Prop) [DecidablePred bad]
    (start N L : ℕ) (hL : 0 < L)
    (hloss : 2*(L-1) + L*((Finset.range N).filter
      (fun i => bad (start+i))).card < N) :
    ∃ c : ℕ, start ≤ c*L ∧ (c+1)*L ≤ start+N ∧
      ∀ n : ℕ, c*L ≤ n → n < (c+1)*L → ¬ bad n := by
  classical
  let a := (start + L - 1) / L
  let b := (start + N) / L
  have ha₀ : start ≤ a * L := by
    have e := Nat.mod_add_div (start + L - 1) L
    have h := Nat.mod_lt (start + L - 1) hL
    dsimp [a]
    rw [mul_comm]
    omega
  have ha₁ : a * L ≤ start + L - 1 := Nat.div_mul_le_self _ _
  have hb₀ : b * L ≤ start + N := Nat.div_mul_le_self _ _
  have hb₁ : start + N < b * L + L := by
    have e := Nat.mod_add_div (start+N) L
    have h := Nat.mod_lt (start+N) hL
    dsimp [b]
    rw [mul_comm ((start + N) / L) L]
    omega
  have hab : a ≤ b := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right L h.le
    omega
  have cover : N ≤ 2*(L-1) + (b-a)*L := by
    have hmul : (b-a)*L + a*L = b*L := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hab]
    omega
  by_contra! h
  have pick : ∀ c ∈ Finset.Ico a b, ∃ n, c*L ≤ n ∧ n < (c+1)*L ∧ bad n := by
    intro c hc
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hc
    have hs := ha₀.trans (Nat.mul_le_mul_right L hl)
    have ht := (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hr)).trans hb₀
    exact h c hs ht
  let point (c : ℕ) : ℕ :=
    if hmem : c ∈ Finset.Ico a b then (Classical.choose (pick c hmem)) - start else 0
  have bound (c : ℕ) (hc : c ∈ Finset.Ico a b) :
      c*L ≤ start + point c ∧ start + point c < (c+1)*L ∧ bad (start + point c) := by
    obtain ⟨hl, _, _⟩ := Classical.choose_spec (pick c hc)
    have hs := ha₀.trans (Nat.mul_le_mul_right L (Finset.mem_Ico.mp hc).1) |>.trans hl
    have he : start + point c = Classical.choose (pick c hc) := by
      simp only [point, dif_pos hc]
      omega
    rw [he]
    exact Classical.choose_spec (pick c hc)
  let B := (Finset.range N).filter (fun i => bad (start+i))
  have card : (Finset.Ico a b).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn point
    · intro c hc
      have hh := bound c hc
      have ht : (c+1)*L ≤ start+N :=
        (Nat.mul_le_mul_right L
          (show c+1 ≤ b from Nat.succ_le_of_lt (Finset.mem_Ico.mp hc).2)).trans hb₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh.2.2⟩
    · intro c hc d hd he
      have hc' := bound c hc
      have hd' := bound d hd
      rcases lt_trichotomy c d with hcd | hcd | hdc
      · have ht : (c+1)*L ≤ d*L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hcd)
        omega
      · exact hcd
      · have ht : (d+1)*L ≤ c*L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hdc)
        omega
  have hcard : b - a ≤ B.card := by simpa only [Nat.card_Ico] using card
  have hmul : (b-a)*L ≤ L*B.card := calc
    _ ≤ B.card*L := Nat.mul_le_mul_right L hcard
    _ = _ := Nat.mul_comm _ _
  change 2*(L-1) + L*B.card < N at hloss
  omega

#print axioms aligned_block_from_loss
end Erdos406
