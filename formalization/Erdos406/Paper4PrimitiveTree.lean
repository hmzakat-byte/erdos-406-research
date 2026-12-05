import Erdos406.Paper4PrimitiveProduct
import UniformBlocks.Bernstein

open scoped BigOperators

namespace Erdos406

/-- Split clean words at the most significant digit. -/
theorem sum_cleanWords_succ_high {α : Type*} [AddCommMonoid α] (n : ℕ) (F : ℕ → α) :
    (∑ b ∈ cleanWords (n + 1), F b) =
      (∑ b ∈ cleanWords n, F b) + ∑ b ∈ cleanWords n, F (b + 3^n) := by
  induction n generalizing F with
  | zero =>
      rw [sum_cleanWords_succ 0 F]
      simp [cleanWords]
  | succ n ih =>
      rw [sum_cleanWords_succ (n+1) F, ih (fun b => F (3*b)), ih (fun b => F (3*b+1)),
        sum_cleanWords_succ n F, sum_cleanWords_succ n (fun b => F (b+3^(n+1)))]
      have h0 (b : ℕ) : 3*(b+3^n) = 3*b+3^(n+1) := by
        rw [pow_succ]
        ring
      have h1 (b : ℕ) : 3*b+3^(n+1)+1 = 3*b+1+3^(n+1) := by ring
      simp only [h0, h1]
      abel

/-- Lemma 2 iterated from the terminal weights on the binary prefix tree.
Extra digits above the phases in the product repeat every summand equally. -/
theorem cleanWords_weighted_product (f : ℝ → ℝ) (rho : ℝ)
    (hw : UniformBlocks.WeightedCosine f rho) (x : ℕ → ℕ → ℝ)
    (l k : ℕ) (hkl : k ≤ l)
    (hx : ∀ i ≤ k, ∀ b ∈ cleanWords i, x i b ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i < l, ∀ j ≤ i, j ≤ k → ∀ b ∈ cleanWords i, x j (b+3^i) = x j b)
    (hc : ∀ i < k, ∀ b ∈ cleanWords i,
      ∃ d e : Fin 3, d ≠ e ∧ x (i+1) b = child (x i b) d ∧
        x (i+1) (b+3^i) = child (x i b) e) :
    (∑ b ∈ cleanWords l, ∏ i ∈ Finset.range k, |Real.cos (Real.pi * x (i+1) b)|) ≤
      (2:ℝ)^(l-k) * (2*rho)^k * f (x 0 0) := by
  let P (i b : ℕ) : ℝ := ∏ j ∈ Finset.range i, |Real.cos (Real.pi * x (j+1) b)|
  have hP (i b : ℕ) : 0 ≤ P i b := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hStable (i : ℕ) (hi : i < l) (j : ℕ) (hji : j ≤ i) (hjk : j ≤ k)
      (b : ℕ) (hb : b ∈ cleanWords i) : P j (b + 3^i) = P j b := by
    unfold P
    apply Finset.prod_congr rfl
    intro m hm
    have hm' := Finset.mem_range.mp hm
    rw [hs i hi (m+1) (by omega) (by omega) b hb]
  have hrho : 0 ≤ 2*rho := by
    have hzero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hpos : 0 < f 0 := zero_lt_one.trans_le (hw.2.1 0 hzero).1
    have hp := hw.1 0 hzero 0 1 (by decide)
    have hq : 0 ≤
        |Real.cos (Real.pi * UniformBlocks.child 0 0)| * f (UniformBlocks.child 0 0) +
        |Real.cos (Real.pi * UniformBlocks.child 0 1)| * f (UniformBlocks.child 0 1) := by
      have h0 : UniformBlocks.child 0 0 ∈ Set.Icc (0:ℝ) 1 := by
        norm_num [UniformBlocks.child]
      have h1 : UniformBlocks.child 0 1 ∈ Set.Icc (0:ℝ) 1 := by
        norm_num [UniformBlocks.child]
      exact add_nonneg
        (mul_nonneg (abs_nonneg _) (zero_le_one.trans (hw.2.1 _ h0).1))
        (mul_nonneg (abs_nonneg _) (zero_le_one.trans (hw.2.1 _ h1).1))
    exact (mul_nonneg_iff_of_pos_right hpos).mp (hq.trans hp)
  have hWeighted : ∀ i ≤ k,
      (∑ b ∈ cleanWords i, P i b * f (x i b)) ≤ (2*rho)^i * f (x 0 0) := by
    intro i
    induction i with
    | zero =>
        intro _
        simp [cleanWords, P]
    | succ i ih =>
        intro hi
        have hik : i < k := by omega
        have hil : i < l := by omega
        have hPair (b : ℕ) (hb : b ∈ cleanWords i) :
            P (i+1) b * f (x (i+1) b) + P (i+1) (b+3^i) * f (x (i+1) (b+3^i)) ≤
              (2*rho) * (P i b * f (x i b)) := by
          obtain ⟨d,e,hde,hd,he⟩ := hc i hik b hb
          have hlocal :
              |Real.cos (Real.pi * x (i+1) b)| * f (x (i+1) b) +
              |Real.cos (Real.pi * x (i+1) (b+3^i))| * f (x (i+1) (b+3^i)) ≤
                2*rho*f (x i b) := by
            rw [hd, he]
            exact hw.1 _ (hx i hik.le b hb) d e hde
          have hp (a : ℕ) : P (i+1) a = P i a * |Real.cos (Real.pi * x (i+1) a)| := by
            simp only [P, Finset.prod_range_succ]
          rw [hp, hp, hStable i hil i le_rfl hik.le b hb]
          calc
            _ = P i b *
                (|Real.cos (Real.pi * x (i+1) b)| * f (x (i+1) b) +
                |Real.cos (Real.pi * x (i+1) (b+3^i))| * f (x (i+1) (b+3^i))) := by ring
            _ ≤ P i b * (2*rho*f (x i b)) := mul_le_mul_of_nonneg_left hlocal (hP i b)
            _ = _ := by ring
        calc
          _ = ∑ b ∈ cleanWords i,
              (P (i+1) b * f (x (i+1) b) + P (i+1) (b+3^i) * f (x (i+1) (b+3^i))) := by
                rw [sum_cleanWords_succ_high i, Finset.sum_add_distrib]
          _ ≤ ∑ b ∈ cleanWords i, (2*rho) * (P i b * f (x i b)) :=
            Finset.sum_le_sum hPair
          _ = (2*rho) * (∑ b ∈ cleanWords i, P i b * f (x i b)) := by
                rw [Finset.mul_sum]
          _ ≤ (2*rho)*((2*rho)^i * f (x 0 0)) := mul_le_mul_of_nonneg_left (ih hik.le) hrho
          _ = _ := by rw [pow_succ]; ring
  have hUnweighted : (∑ b ∈ cleanWords k, P k b) ≤ (2*rho)^k * f (x 0 0) := by
    refine le_trans (Finset.sum_le_sum ?_) (hWeighted k le_rfl)
    intro b hb
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw.2.1 _ (hx k le_rfl b hb)).1 (hP k b)
  have hExtend : ∀ i, k ≤ i → i ≤ l →
      (∑ b ∈ cleanWords i, P k b) = (2:ℝ)^(i-k) * (∑ b ∈ cleanWords k, P k b) := by
    intro i
    induction i with
    | zero =>
        intro hki _
        have hk : k = 0 := by omega
        subst k
        simp
    | succ i ih =>
        intro hki hil
        by_cases he : i+1 = k
        · rw [he, Nat.sub_self, pow_zero, one_mul]
        have hi : k ≤ i := by omega
        have hsum : (∑ b ∈ cleanWords i, P k (b + 3^i)) = ∑ b ∈ cleanWords i, P k b :=
          Finset.sum_congr rfl (hStable i (by omega) k hi le_rfl)
        rw [sum_cleanWords_succ_high i (P k), hsum, ih hi (by omega),
          show i+1-k = (i-k)+1 by omega, pow_succ]
        ring
  change (∑ b ∈ cleanWords l, P k b) ≤ _
  rw [hExtend l hkl le_rfl]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hUnweighted (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (l-k))

end Erdos406

#print axioms Erdos406.sum_cleanWords_succ_high
#print axioms Erdos406.cleanWords_weighted_product
