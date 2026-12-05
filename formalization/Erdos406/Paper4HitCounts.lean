import Erdos406.Paper4LiftIndicators

/-! Even-index intervals and the two counts used in Theorem 1. -/

open Finset
open scoped BigOperators

namespace Erdos406

def evenStart (start : ℕ) : ℕ := (start+1)/2

def evenCount (start N : ℕ) : ℕ := (start+N+1)/2 - evenStart start

open Classical in
noncomputable def firstHitCount (k start N : ℕ) : ℕ :=
  ((range N).filter (fun i => bad k (start+i) ∧ ¬ bad (k+1) (start+i))).card

theorem even_interval_mem_iff (start N s : ℕ) :
    (evenStart start ≤ s ∧ s < evenStart start + evenCount start N) ↔
      (start ≤ 2*s ∧ 2*s < start + N) := by
  simp only [evenCount, evenStart]
  omega

theorem evenCount_ge (start N : ℕ) : N/2 ≤ evenCount start N := by
  simp only [evenCount, evenStart]
  omega

theorem evenCount_half (start N : ℕ) :
    |(evenCount start N : ℝ) - (N : ℝ)/2| ≤ 1 := by
  have hlo : N ≤ 2*evenCount start N + 1 := by
    simp only [evenCount, evenStart]
    omega
  have hhi : 2*evenCount start N ≤ N + 1 := by
    simp only [evenCount, evenStart]
    omega
  have hlo' : (N : ℝ) ≤ 2*(evenCount start N : ℝ)+1 := by exact_mod_cast hlo
  have hhi' : (2 : ℝ)*(evenCount start N : ℝ) ≤ N+1 := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

theorem bad_succ_iff {k n : ℕ} :
    bad (k+1) n ↔ bad k n ∧ ternaryDigit (2^n) (k+1) ≠ 2 := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h (k+1) (by omega)⟩
  · rintro ⟨hk, hnext⟩ j hj
    by_cases hjk : j < k+1
    · exact hk j hjk
    · rwa [show j = k+1 by omega]

theorem first_hit_iff {k n : ℕ} :
    bad k n ∧ ¬ bad (k+1) n ↔ bad k n ∧ ternaryDigit (2^n) (k+1) = 2 := by
  classical
  rw [bad_succ_iff]
  tauto

theorem firstHitCount_pos_iff (k start N : ℕ) :
    0 < firstHitCount k start N ↔
      ∃ n : ℕ, start ≤ n ∧ n < start+N ∧ bad k n ∧ ternaryDigit (2^n) (k+1) = 2 := by
  classical
  rw [firstHitCount, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hiN, hp⟩ := Finset.mem_filter.mp hi
    have hlt : i < N := Finset.mem_range.mp hiN
    exact ⟨start+i, by omega, by omega, (first_hit_iff.mp hp).1, (first_hit_iff.mp hp).2⟩
  · rintro ⟨n, hlo, hhi, hk, hhit⟩
    refine ⟨n-start, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [show start+(n-start)=n by omega]
    exact first_hit_iff.mpr ⟨hk, hhit⟩

open Classical in
theorem clean4_sub_succ_nat (k s : ℕ) :
    clean4 k (s:ℤ) - clean4 (k+1) (s:ℤ) =
      if bad k (2*s) ∧ ¬ bad (k+1) (2*s) then 1 else 0 := by
  classical
  rw [clean4Nat, clean4Nat]
  by_cases hk : bad k (2*s)
  · by_cases hk' : bad (k+1) (2*s) <;> simp [hk,hk']
  · have hk' : ¬ bad (k+1) (2*s) := fun h => hk (bad_succ_iff.mp h).1
    simp [hk,hk']

open Classical in
private theorem even_filter_card (start N : ℕ) (B : ℕ → Prop)
    (he : ∀ n : ℕ, B n → n % 2 = 0) :
    ((range N).filter (fun i => B (start+i))).card =
      ((range (evenCount start N)).filter
        (fun j => B (2*(evenStart start+j)))).card := by
  apply Finset.card_nbij' (fun i => (start+i)/2-evenStart start)
    (fun j => 2*(evenStart start+j)-start)
  · intro i hi
    obtain ⟨hiN,hB⟩ := Finset.mem_filter.mp hi
    have hlt := Finset.mem_range.mp hiN
    have hem := he _ hB
    have hdouble : 2*((start+i)/2) = start+i := by omega
    obtain ⟨hlo,hhi⟩ := (even_interval_mem_iff start N ((start+i)/2)).mpr
      ⟨by omega, by omega⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show evenStart start + ((start+i)/2-evenStart start) = (start+i)/2 by omega, hdouble]
  · intro j hj
    obtain ⟨hjM,hB⟩ := Finset.mem_filter.mp hj
    have hlt := Finset.mem_range.mp hjM
    obtain ⟨hlo,hhi⟩ := (even_interval_mem_iff start N (evenStart start+j)).mp
      ⟨by omega, by omega⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show start+(2*(evenStart start+j)-start)=2*(evenStart start+j) by omega]
  · intro i hi
    obtain ⟨hiN,hB⟩ := Finset.mem_filter.mp hi
    have hlt := Finset.mem_range.mp hiN
    have hem := he _ hB
    have hdouble : 2*((start+i)/2) = start+i := by omega
    have hlo := ((even_interval_mem_iff start N ((start+i)/2)).mpr ⟨by omega, by omega⟩).1
    omega
  · intro j hj
    obtain ⟨hjM,_⟩ := Finset.mem_filter.mp hj
    have hlt := Finset.mem_range.mp hjM
    have hlo := ((even_interval_mem_iff start N (evenStart start+j)).mp ⟨by omega, by omega⟩).1
    omega

theorem unresolved_eq_even_sum (k start N : ℕ) :
    (unresolved k start N : ℝ) =
      ∑ j ∈ Finset.range (evenCount start N), clean4 k ((evenStart start+j : ℕ):ℤ) := by
  classical
  unfold unresolved
  rw [even_filter_card start N (bad k) (fun _ => badEven)]
  simp_rw [clean4Nat]
  rw [← Finset.sum_filter]
  simp

theorem firstHitCount_eq_even_sum (k start N : ℕ) :
    (firstHitCount k start N : ℝ) =
      ∑ j ∈ Finset.range (evenCount start N),
        (clean4 k ((evenStart start+j : ℕ):ℤ) -
          clean4 (k+1) ((evenStart start+j : ℕ):ℤ)) := by
  classical
  have hcard := even_filter_card start N (fun n => bad k n ∧ ¬ bad (k+1) n)
    (fun _ h => badEven h.1)
  have heq : firstHitCount k start N =
      (@Finset.filter ℕ (fun i => bad k (start+i) ∧ ¬ bad (k+1) (start+i))
        (fun _ => Classical.propDecidable _) (range N)).card := by
    unfold firstHitCount
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
  rw [heq, hcard]
  simp_rw [clean4_sub_succ_nat]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext j
  simp only [Finset.mem_filter]

end Erdos406

#print axioms Erdos406.even_interval_mem_iff
#print axioms Erdos406.evenCount_ge
#print axioms Erdos406.evenCount_half
#print axioms Erdos406.bad_succ_iff
#print axioms Erdos406.first_hit_iff
#print axioms Erdos406.firstHitCount_pos_iff
#print axioms Erdos406.clean4_sub_succ_nat
#print axioms Erdos406.unresolved_eq_even_sum
#print axioms Erdos406.firstHitCount_eq_even_sum
