import Erdos406.Paper4PrimitiveReindex
import Erdos406.Paper4PrimitiveChildren
import Erdos406.Paper4PrimitiveTree

/-! The primitive Fourier estimate (Lemma 3 of the uniform-blocks paper). -/

open Finset
open scoped BigOperators

namespace Erdos406

private theorem cleanWords_mono {i l a : ℕ} (hi : i ≤ l)
    (ha : a ∈ cleanWords i) : a ∈ cleanWords l := by
  obtain ⟨hb, hd⟩ := mem_cleanWords.mp ha
  have hb' : a < 3^l := hb.trans_le (Nat.pow_le_pow_right (by decide) hi)
  -- A word below 3^i has only zero digits at levels i and above.
  refine mem_cleanWords.mpr ⟨hb', fun j _ => ?_⟩
  by_cases hj : j < i
  · exact hd j hj
  · have hq : a < 3^j := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [ternaryDigit, Nat.div_eq_of_lt hq]

private theorem cleanWords_append_one {i a : ℕ} (ha : a ∈ cleanWords i) :
    a + 3^i ∈ cleanWords (i+1) := by
  have hOne : 1 ∈ cleanWords 1 := by
    exact cleanWords_prefix_one (by simp [cleanWords] : 0 ∈ cleanWords 0)
  simpa only [mul_one] using
    (cleanWords_join i 1 a 1 (mem_cleanWords.mp ha).1 (by decide)).2 ⟨ha,hOne⟩

/-- Lemma 3 for any symmetric weight and parameter certified by Lemma 2. -/
theorem primitive_weighted (f : ℝ → ℝ) (rho : ℝ)
    (hw : UniformBlocks.WeightedCosine f rho)
    (hf : f (2/3) = f (1/3)) (hrho : 0 < rho) (hunit : rho ≤ 1)
    (r : ℕ) (t : ℤ) (hr : 1 ≤ r) (ht : ¬ (3 : ℤ) ∣ t) :
    ‖primitive r t‖ ≤ (f (1/3) / (2*rho)) * (2 * Real.sqrt rho)^r := by
  classical
  let ell := (r+2)/2
  let h := r+1-ell
  let l := ell-1
  let k := h-1
  have hlo : 1 ≤ ell := by dsimp [ell]; omega
  have hhi : ell ≤ r := by dsimp [ell]; omega
  have hsplit : r+1 ≤ 2*ell := by dsimp [ell]; omega
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hkl : k ≤ l := by dsimp [k,l,h]; omega
  have hell : l+1=ell := by dsimp [l]; omega
  have hhk : k+1=h := by dsimp [k]; omega
  have htotal : h+l=r := by dsimp [h,l]; omega
  have hdouble : r ≤ 2*h := by dsimp [h,ell]; omega
  obtain ⟨u, hu⟩ := Band.lift l
  rw [hell] at hu
  let U := 1+3*u
  have hU : U % 3 = 1 := by simp [U]
  have chooseSlope (a : ℕ) : ∃ s w : ℕ, a ∈ cleanWords l →
      Nat.ModEq (3^h) ((1+3*a)*U*w) 1 ∧
        ∀ b : ℕ, Nat.ModEq (3^(r+1)) (4^(s+3^l*w*b)) (1+3*a+3^ell*b) := by
    by_cases ha : a ∈ cleanWords l
    · have hla : 1+3*a < 3^ell := by
        have hpre := cleanWords_prefix_one ha
        rw [hell] at hpre
        exact (mem_cleanWords.mp hpre).1
      obtain ⟨s,w,_,_,hw',htr⟩ :=
        quartic_exponent_transport_of_lift r ell (1+3*a) U hlo hhi hsplit hla
          (by omega) hu hU
      exact ⟨s,w,fun _ => ⟨hw',htr⟩⟩
    · exact ⟨0,0,fun h => False.elim (ha h)⟩
  choose s w hChoice using chooseSlope
  let x (i a : ℕ) : ℝ := phasePrefix (i+1) (t*(w a:ℤ))
  have hstart : (0:ℕ) ∈ cleanWords l := by
    exact mem_cleanWords.mpr ⟨by positivity, by simp [ternaryDigit]⟩
  have hsuff (i b : ℕ) (hi : i < l) (hb : b ∈ cleanWords i) :
      b ∈ cleanWords l ∧ b+3^i ∈ cleanWords l :=
    ⟨cleanWords_mono (by omega) hb, cleanWords_mono (by omega) (cleanWords_append_one hb)⟩
  have hnat (i b : ℕ) : 1+3*(b+3^i) = 1+3*b+3^(i+1) := by
    rw [pow_succ]
    ring
  have hxs : ∀ i < l, ∀ j ≤ i, j ≤ k → ∀ b ∈ cleanWords i,
      x j (b+3^i) = x j b := by
    intro i hi j hji hj b hb
    obtain ⟨ha, ha'⟩ := hsuff i b hi hb
    apply (phasePrefix_inverse_modEq (by omega : j+1 ≤ h) ht
      (hChoice (b+3^i) ha').1 (hChoice b ha).1).2
    rw [hnat]
    have hd : (3:ℕ)^(j+1) ∣ 3^(i+1) := pow_dvd_pow _ (by omega)
    simpa using hd.modEq_zero_nat.add_left (1+3*b)
  have hxc : ∀ i < k, ∀ b ∈ cleanWords i, ∃ d e : Fin 3, d ≠ e ∧
      x (i+1) b = child (x i b) d ∧ x (i+1) (b+3^i) = child (x i b) e := by
    intro i hi b hb
    obtain ⟨ha,ha'⟩ := hsuff i b (by omega) hb
    have H := (hChoice (b+3^i) ha').1
    rw [hnat] at H
    exact phasePrefix_children (by omega : i+1+1 ≤ h) ht (hChoice b ha).1 H
  have hxrange : ∀ i ≤ k, ∀ b ∈ cleanWords i, x i b ∈ Set.Icc (0:ℝ) 1 := by
    intro i _ b _
    exact phasePrefix_mem _ _
  have tree := cleanWords_weighted_product f rho hw x l k hkl hxrange hxs hxc
  have hfirst (a : ℕ) (ha : a ∈ cleanWords l) : x 0 a = 1/3 ∨ x 0 a = 2/3 := by
    exact phasePrefix_one_of_inverse hh ht (hChoice a ha).1
  have hfirstcos (a : ℕ) (ha : a ∈ cleanWords l) :
      |Real.cos (Real.pi * x 0 a)| = (1:ℝ)/2 := by
    exact phasePrefix_one_cos (hfirst a ha)
  have hfx : f (x 0 0) = f (1/3) := by
    rcases hfirst 0 hstart with hx | hx
    · rw [hx]
    · rw [hx, hf]
  rw [hfx] at tree
  have normBound := primitive_norm_split r ell hlo (by omega) t s w
    (fun a ha b _ => (hChoice a ha).2 b)
  change ‖primitive r t‖ ≤ (2:ℝ)^h *
    ∑ a ∈ cleanWords l, ∏ i ∈ Finset.range h, |Real.cos (Real.pi * x i a)| at normBound
  have factor : (∑ a ∈ cleanWords l, ∏ i ∈ Finset.range h, |Real.cos (Real.pi * x i a)|) =
      (∑ a ∈ cleanWords l, ∏ i ∈ Finset.range k, |Real.cos (Real.pi * x (i+1) a)|) *
        (1/2:ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← hhk, Finset.prod_range_succ', hfirstcos a ha]
  rw [factor] at normBound
  have heb : (2:ℝ)^h * ((2:ℝ)^(l-k) * (2*rho)^k * f (1/3) * (1/2)) =
      (2:ℝ)^r * (f (1/3) / (2*rho)) * rho^h := by
    have e : (l-k)+k=l := by omega
    have ep : rho^h = rho^k*rho := by rw [← hhk, pow_succ]
    rw [ep, mul_pow]
    calc
      _ = ((2:ℝ)^h * ((2:ℝ)^(l-k) * (2:ℝ)^k)) *
          (rho^k * f (1/3) * (1/2)) := by ring
      _ = _ := by
        rw [← pow_add (2:ℝ) (l-k) k, e, ← pow_add, htotal]
        field_simp [hrho.ne']
        ring
  have hbpos : 0 ≤ f (1/3) / (2*rho) :=
    div_nonneg (zero_le_one.trans (hw.2.1 (1/3) (by norm_num [Set.mem_Icc])).1) (by positivity)
  have hpow : rho^h ≤ (Real.sqrt rho)^r := by
    have H := pow_le_pow_of_le_one (Real.sqrt_nonneg rho)
      (Real.sqrt_le_one.mpr hunit) hdouble
    rw [pow_mul, Real.sq_sqrt hrho.le] at H
    exact H
  calc
    ‖primitive r t‖ ≤ (2:ℝ)^h * ((2:ℝ)^(l-k)*(2*rho)^k*f (1/3)*(1/2)) :=
      normBound.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right tree (by norm_num)) (by positivity))
    _ = (2:ℝ)^r * (f (1/3) / (2*rho)) * rho^h := heb
    _ ≤ (2:ℝ)^r * (f (1/3) / (2*rho)) * (Real.sqrt rho)^r :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) hbpos)
    _ = _ := by rw [mul_pow]; ring

theorem quartic_primitive (r : ℕ) (t : ℤ) (hr : 1 ≤ r) (ht : ¬ (3 : ℤ) ∣ t) :
    ‖primitive r t‖ ≤ p4Beta*p4A^r := by
  exact primitive_weighted UniformBlocks.f_4 (79705/100000) UniformBlocks.weightedCosine_f4
    (by norm_num [UniformBlocks.f_4,min_def]) (by norm_num) (by norm_num) r t hr ht

theorem quadratic_primitive (r : ℕ) (t : ℤ) (hr : 1 ≤ r) (ht : ¬ (3 : ℤ) ∣ t) :
    ‖primitive r t‖ ≤
      (UniformBlocks.f_2 (1/3) / (2*(4/5))) * (2 * Real.sqrt (4/5))^r := by
  exact primitive_weighted UniformBlocks.f_2 (4/5) UniformBlocks.weightedCosine_f2
    (by norm_num [UniformBlocks.f_2,min_def]) (by norm_num) (by norm_num) r t hr ht

theorem quartic_primitive_star (r : ℕ) (t : ℤ) (hr : 1 ≤ r) (ht : ¬ (3 : ℤ) ∣ t) :
    ‖primitive r t‖ ≤
      (UniformBlocks.f_4 (1/3) / (2*(79704/100000))) *
        (2 * Real.sqrt (79704/100000))^r := by
  exact primitive_weighted UniformBlocks.f_4 (79704/100000) UniformBlocks.weightedCosine_f4_star
    (by norm_num [UniformBlocks.f_4,min_def]) (by norm_num) (by norm_num) r t hr ht

#print axioms primitive_weighted
#print axioms quartic_primitive
#print axioms quadratic_primitive
#print axioms quartic_primitive_star

end Erdos406
