import Erdos406.Paper4Order
import Mathlib.Data.Finset.Card

namespace Erdos406

theorem quartic_unit_residue_bijection (r : ℕ) :
    Set.BijOn (fun s : ℕ => 4^s % 3^(r+1)) (Set.Iio (3^r))
      {x : ℕ | x < 3^(r+1) ∧ x % 3 = 1} := by
  let M : ℕ := 3^(r+1)
  let P := Finset.range (3^r)
  let Q := P.image (fun i : ℕ => 1+3*i)
  let F : ℕ → ℕ := fun s => 4^s % M
  have hM : M = 3^r * 3 := rfl
  have hQ (x : ℕ) : x ∈ Q ↔ x < M ∧ x % 3 = 1 := by
    change x ∈ P.image (fun i : ℕ => 1+3*i) ↔ _
    constructor
    · intro hx
      obtain ⟨i,hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' := Finset.mem_range.mp hi
      omega
    · rintro ⟨hx,hmod⟩
      refine Finset.mem_image.mpr ⟨x/3, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  have hRange (s : ℕ) : F s < M ∧ F s % 3 = 1 := by
    change 4^s % M < M ∧ (4^s % M)%3 = 1
    refine ⟨Nat.mod_lt _ (by rw [hM]; positivity), ?_⟩
    rw [hM, Nat.mod_mul_left_mod]
    simpa [Nat.ModEq] using (show Nat.ModEq 3 4 1 by decide).pow s
  have hOrderInj : Set.InjOn (fun s : ℕ => (4 : ZMod M)^s) (Set.Iio (3^r)) := by
    have hOrder : orderOf (4 : ZMod M) = 3^r := quartic_order r
    rw [← hOrder]
    exact pow_injOn_Iio_orderOf
  have hInj : Set.InjOn F (Set.Iio (3^r)) := by
    intro a ha b hb he
    apply hOrderInj ha hb
    have hMod : Nat.ModEq M (4^a) (4^b) := he
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.eq_iff_modEq_nat M).2 hMod
  have hSubset : P.image F ⊆ Q := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    exact (hQ _).mpr (hRange s)
  have hCardP : (P.image F).card = P.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact hInj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) he
  have hCardQ : Q.card = P.card := by
    apply Finset.card_image_of_injective
    intro a b he
    change 1 + 3*a = 1 + 3*b at he
    omega
  have hEq : P.image F = Q := Finset.eq_of_subset_of_card_le hSubset (by rw [hCardP,hCardQ])
  change Set.BijOn F (Set.Iio (3^r)) {x : ℕ | x < M ∧ x%3=1}
  refine ⟨fun s _ => hRange s, hInj, ?_⟩
  intro x hx
  have hxQ := (hQ x).mpr hx
  rw [← hEq] at hxQ
  obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hxQ
  exact ⟨s,Finset.mem_range.mp hs,he⟩

end Erdos406

#print axioms Erdos406.quartic_unit_residue_bijection
