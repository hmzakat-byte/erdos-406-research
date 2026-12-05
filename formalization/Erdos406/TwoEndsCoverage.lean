import Erdos406.Paper4Lifts

/-!
The two-ends extension of Paper 3. The executable verification of the
low-102-trit premise and the earlier cutoff are explicit inputs.
-/

namespace Erdos406

private theorem twoEnds_hit
    (scan : ∀ r u : ℕ, r < 3^23 → u < 3^14 →
      hasTwoThrough (3^47 + 1 + 2*(r + 3^23*u)) 101)
    (n : ℕ) (lo : 3^47 < n) (hi : n ≤ 3^47 + 2*3^37) :
    hasTwoThrough n 101 := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨s, hs⟩ := he
    let v := (n - (3^47 + 1)) / 2
    have hn : n = 3^47 + 1 + 2*v := by
      dsimp [v]
      norm_num at lo ⊢
      omega
    have hv : v < 3^37 := by
      norm_num at hn hi ⊢
      omega
    have hu : v / 3^23 < 3^14 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (3:ℕ)^23)).2
      exact hv.trans_eq (by decide)
    rw [hn, ← Nat.mod_add_div v (3^23)]
    exact scan _ _ (Nat.mod_lt _ (by positivity)) hu
  · obtain ⟨s, hs⟩ := ho
    refine ⟨0, by decide, ?_⟩
    have h4 : Nat.ModEq 3 (4^s) 1 := by
      simpa using (show Nat.ModEq 3 4 1 by decide).pow s
    simpa [ternaryDigit, hs, pow_add, pow_mul, Nat.ModEq, show (2:ℕ)^2 = 4 by decide] using
      h4.mul_right (2:ℕ)

/-- Extend the previously verified interval using only the trailing scan. -/
theorem twoEnds_coverage
    (prior : ∀ n : ℕ, n ≤ 3^47 + 3^27 - 1 → (clean n ↔ exception n))
    (scan : ∀ r u : ℕ, r < 3^23 → u < 3^14 →
      hasTwoThrough (3^47 + 1 + 2*(r + 3^23*u)) 101)
    (n : ℕ) (hn : n ≤ 3^47 + 2*3^37) :
    clean n ↔ exception n := by
  by_cases small : n ≤ 3^47 + 3^27 - 1
  · exact prior n small
  have lo : 3^47 < n := by
    norm_num at small ⊢
    omega
  obtain ⟨i, _, hit⟩ := twoEnds_hit scan n lo hn
  refine iff_of_false (fun hc => hc i hit) ?_
  unfold exception
  norm_num at lo
  omega

private theorem twoEnds_repeat (k n t : ℕ) (hit : hasTwoThrough n k) :
    hasTwoThrough (n + 2*3^k*t) k := by
  have hp : Nat.ModEq (3^(k+1)) (4^(3^k)) 1 := by
    obtain ⟨b, hb⟩ := Band.lift k
    rw [hb]
    simp [Nat.ModEq]
  have congr : Nat.ModEq (3^(k+1)) (2^(n + 2*3^k*t)) (2^n) := by
    rw [pow_add (2:ℕ) n, pow_mul (2:ℕ) (2*3^k), pow_mul (2:ℕ) 2,
      show (2:ℕ)^2 = 4 by decide]
    simpa only [one_pow, mul_one] using (hp.pow t).mul_left (2^n)
  obtain ⟨i, hi, h⟩ := hit
  refine ⟨i, hi, ?_⟩
  have div : (3:ℕ)^(i+1) ∣ 3^(k+1) := pow_dvd_pow _ (by omega)
  exact (digit_congr (congr.of_dvd div)).trans h

/-- Translation preserves every low witness, with the same zero-based cutoff 101. -/
theorem twoEnds_translate
    (scan : ∀ r u : ℕ, r < 3^23 → u < 3^14 →
      hasTwoThrough (3^47 + 1 + 2*(r + 3^23*u)) 101)
    (n t : ℕ) (lo : 3^47 < n) (hi : n ≤ 3^47 + 2*3^37) :
    hasTwoThrough (n + 2*3^101*t) 101 :=
  twoEnds_repeat 101 n t (twoEnds_hit scan n lo hi)

/-- With both ends fixed in E, the middle is determined once the dyadic
modulus covers its entire range. This does not require a clean alphabet. -/
theorem twoEnds_middle_unique (E a L r M M' : ℕ) (prec : 3^L ≤ 2^r)
    (hm : M < 3^L) (hm' : M' < 3^L)
    (hc : Nat.ModEq (2^r) (E + 3^a*M) (E + 3^a*M')) : M = M' := by
  have cop : Nat.Coprime (2^r) (3^a) :=
    ((show Nat.Coprime 2 3 by decide).pow_left r).pow_right a
  have eq := (hc.add_left_cancel' E).cancel_left_of_coprime cop
  exact eq.eq_of_lt_of_lt (hm.trans_le prec) (hm'.trans_le prec)

/-- The three-block scan keeps the constant, linear and quadratic terms.
The discarded terms are multiples of the cube of the block modulus. -/
theorem twoEnds_quadratic (Q b x : ℤ) (u : ℕ) :
    Int.ModEq (Q^3) (x * (1+Q*b)^u)
      (x + Q*(x*b)*u + Q^2*(x*b^2)*(u.choose 2 : ℤ)) := by
  obtain ⟨v, hv⟩ := Band.cubic (Q*b) u
  rw [Int.modEq_iff_dvd, hv]
  refine ⟨-x*((u.choose 3 : ℤ)*b^3 + Q*b^4*v), ?_⟩
  ring

#print axioms twoEnds_coverage
#print axioms twoEnds_translate
#print axioms twoEnds_middle_unique
#print axioms twoEnds_quadratic

end Erdos406
