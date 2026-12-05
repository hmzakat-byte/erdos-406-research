import Erdos406.Definitions
import Mathlib.Tactic

namespace Erdos406

private theorem folded_difference (q x y : ℤ) (hq : 3 ∣ q) (hq' : 1 < q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x < q^2) (hy' : y < q^2)
    (hm : (q-1) ∣ y-x) (hp : (q+1) ∣ y-x) (hu : 3 ∣ y-x) : x = y := by
  obtain ⟨u, eu⟩ := hm
  obtain ⟨v, ev⟩ := hp
  obtain ⟨w, ew⟩ := hu
  have e : 2*(y-x) = (q^2-1)*(u-v) := by
    linear_combination (q+1)*eu - (q-1)*ev
  have hthree : 3 ∣ u-v := by
    obtain ⟨t, ht⟩ := hq
    refine ⟨t*q*(u-v)-2*w, ?_⟩
    linear_combination q*(u-v)*ht + e - 2*ew
  obtain ⟨k, hk⟩ := hthree
  have div : 3*(q^2-1) ∣ 2*(y-x) := by
    exact ⟨k, by rw [e, hk]; ring⟩
  have hsq : 1 < q^2 := by nlinarith
  have e0 := Int.eq_zero_of_abs_lt_dvd div (by rw [abs_lt]; omega)
  omega

/-- The two folded residues, together with the units trit, identify the
integer throughout the entire two-block range. -/
theorem folded_unique (d X Y : ℕ) (hd : 0 < d) (hx : X < (3^d)^2)
    (hy : Y < (3^d)^2) (hm : Nat.ModEq (3^d-1) X Y)
    (hp : Nat.ModEq (3^d+1) X Y) (hu : Nat.ModEq 3 X Y) : X = Y := by
  have hq : 1 < (3:ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  have hdiv : (3:ℤ) ∣ 3^d := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [pow_succ]
    exact dvd_mul_left _ _
  have hminus := Nat.modEq_iff_dvd.mp hm
  rw [Int.ofNat_sub hq.le] at hminus
  have hplus := Nat.modEq_iff_dvd.mp hp
  push_cast at hminus hplus
  exact_mod_cast folded_difference ((3:ℤ)^d) X Y hdiv
    (by exact_mod_cast hq) (by positivity) (by positivity)
    (by exact_mod_cast hx) (by exact_mod_cast hy) hminus hplus
    (Nat.modEq_iff_dvd.mp hu)

def foldedPair (u v : ℤ) : Prop :=
  (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = -1)

theorem paired_digits_iff (u v : ℤ) :
    foldedPair u v ↔ ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧
      u = (a : ℤ) + b ∧ v = (b : ℤ) - a := by
  unfold foldedPair
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨0,0,by norm_num⟩
    · exact ⟨1,1,by norm_num⟩
    · exact ⟨0,1,by norm_num⟩
    · exact ⟨1,0,by norm_num⟩
  · rintro ⟨a,b,ha,hb,rfl,rfl⟩
    omega

def foldWord (d : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, 3^i * f i

private theorem word_bound (d : ℕ) (f : ℕ → ℕ) (hf : ∀ i < d, f i ≤ 1) :
    foldWord d f < 3^d := by
  unfold foldWord
  induction d with
  | zero => simp
  | succ d ih =>
    specialize ih (fun i hi => hf i (by omega))
    have h := Nat.mul_le_mul_left (3^d) (hf d (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem word_units (d : ℕ) (f : ℕ → ℕ) (hd : 0 < d) :
    foldWord d f % 3 = f 0 % 3 := by
  unfold foldWord
  cases d with
  | zero => omega
  | succ d =>
    clear hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ 3 d, mul_comm (3^d), mul_assoc 3,
        Nat.add_mul_mod_self_left]
      exact ih

/-- Compatible sum and difference trits reconstruct the entire word.
The units check resolves the ambiguity from the common factor two
of the two folding moduli. -/
theorem folded_reconstruct (d X : ℕ) (u v : ℕ → ℤ) (hd : 0 < d)
    (hx : X < (3^d)^2) (hx₀ : X % 3 = 1)
    (pairs : ∀ i < d, foldedPair (u i) (v i)) (units : u 0 + v 0 = 2)
    (hm : Int.ModEq ((3:ℤ)^d-1) X (∑ i ∈ Finset.range d, 3^i*u i))
    (hp : Int.ModEq ((3:ℤ)^d+1) X (∑ i ∈ Finset.range d, 3^i*v i)) :
    ∃ a b : ℕ → ℕ, (∀ i < d, a i ≤ 1 ∧ b i ≤ 1 ∧
      u i = (a i : ℤ) + b i ∧ v i = (b i : ℤ) - a i) ∧
      X = 3^d * foldWord d a + foldWord d b := by
  have each : ∀ i : ℕ, ∃ a b : ℕ, i < d → a ≤ 1 ∧ b ≤ 1 ∧
      u i = (a : ℤ) + b ∧ v i = (b : ℤ) - a := by
    intro i
    by_cases hi : i < d
    · obtain ⟨a,b,h⟩ := (paired_digits_iff _ _).mp (pairs i hi)
      exact ⟨a,b,fun _ => h⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose a b hab using each
  refine ⟨a,b,hab,?_⟩
  have ha := word_bound d a (fun i hi => (hab i hi).1)
  have hb := word_bound d b (fun i hi => (hab i hi).2.1)
  have hb₀ : b 0 = 1 := by
    obtain ⟨_,_,hu,hv⟩ := hab 0 hd
    omega
  have su : (∑ i ∈ Finset.range d, 3^i*u i) =
      (foldWord d a : ℤ) + foldWord d b := by
    unfold foldWord
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(hab i (Finset.mem_range.mp hi)).2.2.1, mul_add]
  have sv : (∑ i ∈ Finset.range d, 3^i*v i) =
      (foldWord d b : ℤ) - foldWord d a := by
    unfold foldWord
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(hab i (Finset.mem_range.mp hi)).2.2.2, mul_sub]
  rw [su] at hm
  rw [sv] at hp
  apply folded_unique d _ _ hd hx
  · have h := Nat.mul_le_mul_left (3^d) (Nat.succ_le_of_lt ha)
    rw [sq]
    rw [Nat.succ_eq_add_one, mul_add, mul_one] at h
    omega
  · apply Nat.modEq_iff_dvd.mpr
    rw [Int.ofNat_sub (Nat.succ_le_of_lt (show 0 < (3:ℕ)^d by positivity))]
    push_cast
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hm
    refine ⟨k+foldWord d a,?_⟩
    linear_combination hk
  · apply Nat.modEq_iff_dvd.mpr
    push_cast
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hp
    refine ⟨k+foldWord d a,?_⟩
    linear_combination hk
  · have hdiv : 3 ∣ (3:ℕ)^d := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ]
      exact dvd_mul_left _ _
    obtain ⟨k,hk⟩ := hdiv
    unfold Nat.ModEq
    rw [hx₀, hk, mul_assoc, add_comm, Nat.add_mul_mod_self_left,
      word_units d b hd, hb₀]

#print axioms folded_unique
#print axioms paired_digits_iff
#print axioms folded_reconstruct

end Erdos406
