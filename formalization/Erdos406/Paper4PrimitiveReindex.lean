import Erdos406.Paper4PrimitiveSplit
import Erdos406.Paper4PrimitiveProduct
import Erdos406.Paper4FourierLifts

/-! Reindex the existing Fourier sum by low and high ternary words. -/

open Finset
open scoped BigOperators

namespace Erdos406

private theorem residue_join_low (p a b : ℕ) (ha : a < p) :
    (a + p*b) % p = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem residue_join_high (p a b : ℕ) (hp : 0 < p) (ha : a < p) :
    (a + p*b) / p = b := by
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, zero_add]

theorem cleanWords_join (ell h a b : ℕ) (ha : a < 3^ell) (hb : b < 3^h) :
    a + 3^ell*b ∈ cleanWords (ell+h) ↔
      a ∈ cleanWords ell ∧ b ∈ cleanWords h := by
  have bound : a + 3^ell*b < 3^(ell+h) := by
    calc
      _ < 3^ell + 3^ell*b := Nat.add_lt_add_right ha _
      _ = 3^ell*(b+1) := by ring
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hlo (j : ℕ) (hj : j < ell) :
      ternaryDigit (a+3^ell*b) j = ternaryDigit a j := by
    apply digit_congr
    have hd : (3:ℕ)^(j+1) ∣ 3^ell*b := (pow_dvd_pow _ (by omega)).mul_right _
    simpa using hd.modEq_zero_nat.add_left a
  have hhi (j : ℕ) :
      ternaryDigit (a+3^ell*b) (ell+j) = ternaryDigit b j := by
    unfold ternaryDigit
    rw [pow_add, ← Nat.div_div_eq_div_mul,
      residue_join_high _ _ _ (by positivity) ha]
  simp only [mem_cleanWords, ha, hb, bound, true_and]
  constructor
  · intro hc
    exact ⟨fun j hj => hlo j hj ▸ hc j (by omega),
      fun j hj => hhi j ▸ hc (ell+j) (by omega)⟩
  · rintro ⟨hl, hh⟩ j hj
    by_cases hjl : j < ell
    · rw [hlo j hjl]
      exact hl j hjl
    · rw [show j = ell+(j-ell) by omega, hhi]
      exact hh _ (by omega)

theorem cleanWords_prefix_one {ell a : ℕ} (h : a ∈ cleanWords ell) :
    1+3*a ∈ cleanWords (ell+1) := by
  rw [show ell+1=1+ell by omega]
  have hOne : 1 ∈ cleanWords 1 := by
    rw [mem_cleanWords]
    refine ⟨by decide, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    decide
  exact (cleanWords_join 1 ell 1 a (by decide) (mem_cleanWords.mp h).1).2 ⟨hOne,h⟩

private theorem bad_from_residue (r n x : ℕ) (hx : x < 3^(r+1))
    (h : Nat.ModEq (3^(r+1)) (4^n) x) :
    bad r (2*n) ↔ x ∈ cleanWords (r+1) := by
  rw [mem_cleanWords]
  simp only [hx, true_and]
  change (∀ j < r+1, ternaryDigit (2^(2*n)) j ≠ 2) ↔ _
  rw [pow_mul]
  change (∀ j < r+1, ternaryDigit (4^n) j ≠ 2) ↔ _
  have eq (j : ℕ) (hj : j < r+1) : ternaryDigit (4^n) j = ternaryDigit x j :=
    digit_congr (h.of_dvd (pow_dvd_pow _ (by omega : j+1 ≤ r+1)))
  exact ⟨fun hb j hj => eq j hj ▸ hb j hj, fun hb j hj => (eq j hj).symm ▸ hb j hj⟩

/-- The summation uses the existing periodic exponent indicator. -/
theorem primitive_join (r ell : ℕ) (hlo : 1 ≤ ell) (hhi : ell ≤ r+1) (t : ℤ)
    (s w : ℕ → ℕ)
    (htransport : ∀ a ∈ cleanWords (ell-1), ∀ b ∈ cleanWords (r+1-ell),
      Nat.ModEq (3^(r+1)) (4^(s a+3^(ell-1)*w a*b)) (1+3*a+3^ell*b)) :
    primitive r t =
      ∑ a ∈ cleanWords (ell-1), ∑ b ∈ cleanWords (r+1-ell),
        cExp (3^r) (t * (((s a+3^(ell-1)*w a*b) % 3^r : ℕ) : ℤ)) := by
  classical
  let h := r+1-ell
  let p := (3:ℕ)^ell
  let q := (3:ℕ)^r
  let m := (3:ℕ)^(r+1)
  let pairs := cleanWords (ell-1) ×ˢ cleanWords h
  let good := (range q).filter (fun n => bad r (2*n))
  let index (ab : ℕ × ℕ) := (s ab.1 + 3^(ell-1)*w ab.1*ab.2) % q
  let repr (ab : ℕ × ℕ) := 1+3*ab.1+p*ab.2
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hell : ell-1+1=ell := by omega
  have hsum : ell+h=r+1 := by dsimp [h]; omega
  have hprod : p*3^h=m := by dsimp [p,m]; rw [← pow_add, hsum]
  have hloWord (ab : ℕ × ℕ) (hab : ab ∈ pairs) : 1+3*ab.1 ∈ cleanWords ell := by
    rw [← hell]
    exact cleanWords_prefix_one (Finset.mem_product.mp hab).1
  have hword (ab : ℕ × ℕ) (hab : ab ∈ pairs) : repr ab ∈ cleanWords (r+1) := by
    have hl := hloWord ab hab
    have hh := (Finset.mem_product.mp hab).2
    rw [← hsum]
    exact (cleanWords_join ell h _ _ (mem_cleanWords.mp hl).1 (mem_cleanWords.mp hh).1).2 ⟨hl,hh⟩
  have hexp (ab : ℕ × ℕ) (hab : ab ∈ pairs) :
      4^(index ab) % m = repr ab := by
    have hm := Finset.mem_product.mp hab
    have he := htransport ab.1 hm.1 ab.2 hm.2
    have hd : Nat.ModEq m (4^(index ab)) (4^(s ab.1 + 3^(ell-1)*w ab.1*ab.2)) := by
      apply (ZMod.eq_iff_modEq_nat m).1
      push_cast
      change (4 : ZMod m)^((s ab.1 + 3^(ell-1)*w ab.1*ab.2) % q) =
        (4 : ZMod m)^(s ab.1 + 3^(ell-1)*w ab.1*ab.2)
      rw [← show orderOf (4 : ZMod m) = q from quartic_order r]
      exact pow_mod_orderOf _ _
    have hm : 4^(index ab) % m = repr ab % m := hd.trans he
    rwa [Nat.mod_eq_of_lt (mem_cleanWords.mp (hword ab hab)).1] at hm
  have hpMod : 3 ∣ p := by
    dsimp [p]
    exact pow_dvd_pow (3:ℕ) hlo
  have reindex : (∑ ab ∈ pairs, cExp q (t*(index ab:ℤ))) =
      ∑ n ∈ good, cExp q (t*(n:ℤ)) := by
    apply Finset.sum_nbij index
    · intro ab hab
      apply Finset.mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
      exact (bad_from_residue r (index ab) (repr ab) (mem_cleanWords.mp (hword ab hab)).1
        (by rw [Nat.ModEq, hexp ab hab, Nat.mod_eq_of_lt (mem_cleanWords.mp (hword ab hab)).1])).2
        (hword ab hab)
    · intro a ha b hb he
      have hre : repr a = repr b := by rw [← hexp a ha, ← hexp b hb, he]
      have hla := (mem_cleanWords.mp (hloWord a ha)).1
      have hlb := (mem_cleanWords.mp (hloWord b hb)).1
      have hf := congrArg (· % p) hre
      have hs := congrArg (· / p) hre
      change (1+3*a.1+p*a.2)%p = (1+3*b.1+p*b.2)%p at hf
      change (1+3*a.1+p*a.2)/p = (1+3*b.1+p*b.2)/p at hs
      rw [residue_join_low _ _ _ hla, residue_join_low _ _ _ hlb] at hf
      rw [residue_join_high _ _ _ hp hla, residue_join_high _ _ _ hp hlb] at hs
      exact Prod.ext (by omega) hs
    · intro n hn
      have hng := Finset.mem_filter.mp hn
      let x := 4^n % m
      have hm : 0 < m := by dsimp [m]; positivity
      have hxm : x < m := Nat.mod_lt _ hm
      have hx3 : x % 3 = 1 := by
        dsimp [x,m]
        rw [pow_succ, Nat.mod_mul_left_mod]
        simpa [Nat.ModEq] using (show Nat.ModEq 3 4 1 by decide).pow n
      have hxw : x ∈ cleanWords (r+1) :=
        (bad_from_residue r n x hxm (by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hxm])).1 hng.2
      let a := (x%p)/3
      let b := x/p
      have hlp : x%p < p := Nat.mod_lt _ hp
      have hbp : b < 3^h := by
        dsimp [b]
        exact (Nat.div_lt_iff_lt_mul hp).2 (by simpa only [mul_comm (3^h) p, hprod] using hxm)
      have hd : x % p + p*b = x := Nat.mod_add_div x p
      have hp3 : (x%p)%3 = 1 := by rw [Nat.mod_mod_of_dvd _ hpMod, hx3]
      have haeq : 1+3*a=x%p := by
        dsimp [a]
        have := Nat.mod_add_div (x%p) 3
        omega
      have hlohi : x%p ∈ cleanWords ell ∧ b ∈ cleanWords h :=
        (cleanWords_join ell h (x%p) b hlp hbp).1 (by rwa [hd,hsum])
      have hal : a < 3^(ell-1) := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).2
        rwa [← pow_succ, hell]
      have haw : a ∈ cleanWords (ell-1) := by
        apply ((cleanWords_join 1 (ell-1) 1 a (by decide) hal).1 _).2
        rw [pow_one, haeq, show 1+(ell-1)=ell by omega]
        exact hlohi.1
      have hab : (a,b) ∈ pairs := Finset.mem_product.mpr ⟨haw,hlohi.2⟩
      refine ⟨(a,b),hab,?_⟩
      apply (quartic_unit_residue_bijection r).2.1 (Nat.mod_lt _ hq) (mem_range.mp hng.1)
      change 4^(index (a,b)) % m = x
      rw [hexp (a,b) hab]
      change 1+3*a+p*b=x
      rw [haeq, hd]
    · intros
      rfl
  calc
    primitive r t = ∑ n ∈ good, cExp q (t*(n:ℤ)) := by
      unfold primitive
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnq : n < q := mem_range.mp hn
      have hem : (n : ℤ) % (3 : ℤ)^r = n := by
        apply Int.emod_eq_of_lt (by positivity)
        exact_mod_cast hnq
      unfold clean4
      rw [hem, Int.toNat_natCast]
      split_ifs <;> simp [q]
    _ = _ := by
      rw [← reindex, Finset.sum_product]

theorem primitive_split (r ell : ℕ) (hlo : 1 ≤ ell) (hhi : ell ≤ r+1) (t : ℤ)
    (s w : ℕ → ℕ)
    (htransport : ∀ a ∈ cleanWords (ell-1), ∀ b ∈ cleanWords (r+1-ell),
      Nat.ModEq (3^(r+1)) (4^(s a+3^(ell-1)*w a*b)) (1+3*a+3^ell*b)) :
    primitive r t =
      ∑ a ∈ cleanWords (ell-1), cExp (3^r) (t*(s a:ℤ)) *
        ∑ b ∈ cleanWords (r+1-ell), cExp (3^(r+1-ell)) ((t*(w a:ℤ))*(b:ℤ)) := by
  rw [primitive_join r ell hlo hhi t s w htransport]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← quartic_split_phase r ell (s a) (w a) b t hlo hhi]
  apply cExp_congr (by positivity)
  apply Int.ModEq.mul_left
  rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]

theorem primitive_norm_split (r ell : ℕ) (hlo : 1 ≤ ell) (hhi : ell ≤ r+1) (t : ℤ)
    (s w : ℕ → ℕ)
    (htransport : ∀ a ∈ cleanWords (ell-1), ∀ b ∈ cleanWords (r+1-ell),
      Nat.ModEq (3^(r+1)) (4^(s a+3^(ell-1)*w a*b)) (1+3*a+3^ell*b)) :
    ‖primitive r t‖ ≤ (2:ℝ)^(r+1-ell) *
      ∑ a ∈ cleanWords (ell-1), ∏ i ∈ Finset.range (r+1-ell),
        |Real.cos (Real.pi * phasePrefix (i+1) (t*(w a:ℤ)))| := by
  rw [primitive_split r ell hlo hhi t s w htransport, mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [norm_mul, Paper4TriangleAux.exp_norm, one_mul, norm_cleanWords_cExp, le_refl]

#print axioms cleanWords_join
#print axioms cleanWords_prefix_one
#print axioms primitive_join
#print axioms primitive_split
#print axioms primitive_norm_split

end Erdos406
