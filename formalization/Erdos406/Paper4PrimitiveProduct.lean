import Erdos406.Paper4PrimitiveSplit

/-! The character sum over a binary ternary word factors into cosine terms. -/

open Finset
open scoped BigOperators

namespace Erdos406

open Paper4MassAux

/-- Least representatives of length-`n` ternary words with digits zero or one. -/
def cleanWords : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (cleanWords n).image (3 * ·) ∪ (cleanWords n).image (fun b => 3 * b + 1)

private theorem ternaryDigit_append_zero (b d : ℕ) (hd : d < 3) :
    ternaryDigit (3*b+d) 0 = d := by
  unfold ternaryDigit
  simp only [pow_zero, Nat.div_one]
  omega

private theorem ternaryDigit_append_succ (b d i : ℕ) (hd : d < 3) :
    ternaryDigit (3*b+d) (i+1) = ternaryDigit b i := by
  unfold ternaryDigit
  rw [show (3:ℕ)^(i+1) = 3*3^i by rw [pow_succ]; ac_rfl,
    ← Nat.div_div_eq_div_mul, show (3*b+d)/3 = b by omega]

theorem mem_cleanWords {n b : ℕ} :
    b ∈ cleanWords n ↔ b < 3^n ∧ ∀ i < n, ternaryDigit b i ≠ 2 := by
  induction n generalizing b with
  | zero => simp [cleanWords, Nat.lt_one_iff]
  | succ n ih =>
    have append (a d : ℕ) (ha : a ∈ cleanWords n) (hd : d < 2) :
        3*a+d < 3^(n+1) ∧ ∀ i < n+1, ternaryDigit (3*a+d) i ≠ 2 := by
      obtain ⟨hb, hdigits⟩ := ih.mp ha
      constructor
      · rw [pow_succ]
        omega
      · intro i hi
        cases i with
        | zero =>
          rw [ternaryDigit_append_zero a d (by omega)]
          omega
        | succ i =>
          rw [ternaryDigit_append_succ a d i (by omega)]
          exact hdigits i (by omega)
    rw [cleanWords, mem_union]
    constructor
    · rintro (ha | ha)
      · obtain ⟨a, hmem, rfl⟩ := mem_image.mp ha
        simpa only [add_zero] using append a 0 hmem (by decide)
      · obtain ⟨a, hmem, rfl⟩ := mem_image.mp ha
        exact append a 1 hmem (by decide)
    · rintro ⟨hb, hdigits⟩
      let a := b/3
      let d := b%3
      have hd : d < 3 := Nat.mod_lt _ (by decide)
      have hd' : d ≠ 2 := by
        simpa [ternaryDigit, d] using hdigits 0 (by omega)
      have he : 3*a+d = b := by dsimp [a, d]; omega
      have ha : a ∈ cleanWords n := by
        apply ih.mpr
        constructor
        · rw [pow_succ] at hb
          omega
        · intro i hi
          have hg := hdigits (i+1) (by omega)
          rw [← he, ternaryDigit_append_succ a d i hd] at hg
          exact hg
      by_cases h : d = 0
      · exact Or.inl (mem_image.mpr ⟨a, ha, by simpa [h] using he⟩)
      · have h' : d = 1 := by omega
        exact Or.inr (mem_image.mpr ⟨a, ha, by simpa [h'] using he⟩)

theorem sum_cleanWords_succ {α : Type*} [AddCommMonoid α] (n : ℕ) (F : ℕ → α) :
    (∑ b ∈ cleanWords (n+1), F b) =
      (∑ b ∈ cleanWords n, F (3*b)) + ∑ b ∈ cleanWords n, F (3*b+1) := by
  have hd : Disjoint ((cleanWords n).image (3*·)) ((cleanWords n).image (fun b => 3*b+1)) := by
    refine disjoint_left.mpr fun x ha hb => ?_
    obtain ⟨a, _, h₁⟩ := mem_image.mp ha
    obtain ⟨b, _, h₂⟩ := mem_image.mp hb
    change 3*a = x at h₁
    change 3*b+1 = x at h₂
    omega
  rw [cleanWords, sum_union hd]
  rw [sum_image (by intro a _ b _ he; change 3*a = 3*b at he; omega),
    sum_image (by intro a _ b _ he; change 3*a+1 = 3*b+1 at he; omega)]

theorem card_cleanWords (n : ℕ) : (cleanWords n).card = 2^n := by
  induction n with
  | zero => simp [cleanWords]
  | succ n ih =>
    simpa [ih, pow_succ, Nat.mul_two] using (sum_cleanWords_succ n (fun _ => (1:ℕ)))

/-- The normalized least residue of a frequency at precision `i`. -/
noncomputable def phasePrefix (i : ℕ) (w : ℤ) : ℝ := ((w % (3:ℤ)^i : ℤ) : ℝ) / (3:ℝ)^i

private theorem cExp_emod (q : ℕ) (hq : 0 < q) (w : ℤ) :
    cExp q (w % (q : ℤ)) = cExp q w := by
  apply cExp_congr hq
  simp [Int.ModEq]

private theorem norm_one_add_cExp (i : ℕ) (w : ℤ) :
    ‖1 + cExp (3^i) w‖ = 2 * |Real.cos (Real.pi * phasePrefix i w)| := by
  let z : ℝ := Real.pi * phasePrefix i w
  have hphase : cExp (3^i) w = Complex.exp (2 * (z:ℂ) * Complex.I) := by
    rw [← cExp_emod (3^i) (by positivity) w]
    unfold cExp
    congr 1
    dsimp [z, phasePrefix]
    push_cast
    ring
  have he (u : ℝ) :
      1 + Complex.exp (2*(u:ℂ)*Complex.I) =
      Complex.exp ((u:ℂ)*Complex.I) * (2 * (Real.cos u : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show (u:ℂ)*Complex.I + (u:ℂ)*Complex.I = 2*(u:ℂ)*Complex.I by ring,
      show (u:ℂ)*Complex.I + (-(u:ℂ))*Complex.I = 0 by ring, Complex.exp_zero, add_comm]
  change ‖1 + cExp (3^i) w‖ = 2 * |Real.cos z|
  rw [hphase, he, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, one_mul, Complex.norm_two]

theorem norm_cleanWords_cExp (h : ℕ) (w : ℤ) :
    ‖∑ b ∈ cleanWords h, cExp (3^h) (w*(b:ℤ))‖ =
      2^h * ∏ i ∈ range h, |Real.cos (Real.pi * phasePrefix (i+1) w)| := by
  induction h with
  | zero => simp [cleanWords, cExp_zero]
  | succ n ih =>
    have hfirst (b : ℕ) :
        cExp (3^(n+1)) (w*((3*b : ℕ) : ℤ)) = cExp (3^n) (w*(b:ℤ)) := by
      rw [pow_succ', show w*((3*b : ℕ) : ℤ) = 3*(w*(b:ℤ)) by push_cast; ring]
      exact cExp_scale 3 (3^n) (by decide) _
    have hsecond (b : ℕ) :
        cExp (3^(n+1)) (w*((3*b+1 : ℕ) : ℤ)) =
          cExp (3^n) (w*(b:ℤ)) * cExp (3^(n+1)) w := by
      rw [show w*((3*b+1 : ℕ) : ℤ) = w*((3*b : ℕ):ℤ)+w by push_cast; ring,
        cExp_add, hfirst]
    rw [sum_cleanWords_succ]
    simp_rw [hfirst, hsecond, ← sum_mul]
    let S := ∑ b ∈ cleanWords n, cExp (3^n) (w*(b:ℤ))
    change ‖S + S * cExp (3^(n+1)) w‖ = _
    rw [show S + S*cExp (3^(n+1)) w = S*(1+cExp (3^(n+1)) w) by ring,
      norm_mul, show ‖S‖ = _ from ih, norm_one_add_cExp, Finset.prod_range_succ, pow_succ (2:ℝ)]
    ring

theorem norm_cleanWords_cExp_normalized (h : ℕ) (w : ℤ) :
    (1/(2:ℝ)^h) * ‖∑ b ∈ cleanWords h, cExp (3^h) (w*(b:ℤ))‖ =
      ∏ i ∈ range h, |Real.cos (Real.pi * phasePrefix (i+1) w)| := by
  rw [norm_cleanWords_cExp]
  have hp : (2:ℝ)^h ≠ 0 := by positivity
  field_simp

#print axioms mem_cleanWords
#print axioms sum_cleanWords_succ
#print axioms card_cleanWords
#print axioms norm_cleanWords_cExp
#print axioms norm_cleanWords_cExp_normalized

end Erdos406
