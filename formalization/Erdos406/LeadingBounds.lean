import Std

/-!
Repeated squaring with outward rounding. Each pair (k, t) appends bit k to
the exponent and removes t low trits of the new interval endpoints.
The list is untrusted. Only small integer inequalities are evaluated.
-/

namespace Erdos406.Leading

private structure Box where
  n : Nat
  s : Nat
  lo : Nat
  hi : Nat

private def Box.valid (b : Box) : Prop :=
  b.lo * 3^b.s ≤ 2^b.n ∧ 2^b.n ≤ b.hi * 3^b.s

private def advance (b : Box) (a : Nat × Nat) : Box :=
  let f := 2^a.1
  let d := 3^a.2
  ⟨b.n+b.n+a.1, a.2+(b.s+b.s), b.lo*b.lo*f/d, (b.hi*b.hi*f+(d-1))/d⟩

private theorem scale (x s k : Nat) :
    (x*x*2^k) * (3^s*3^s) = (x*3^s)*(x*3^s)*2^k := by
  ac_rfl

private theorem round_up (m d : Nat) (hd : 0 < d) :
    m ≤ (m+(d-1))/d*d := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((m+(d-1))/d))
  rw [Nat.succ_mul] at h
  omega

private theorem advance_valid {b : Box} (h : b.valid) (a : Nat × Nat) :
    (advance b a).valid := by
  obtain ⟨hl, hu⟩ := h
  simp only [Box.valid, advance, Nat.pow_add]
  constructor
  · rw [← Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) ?_
    rw [scale]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hl)
  · rw [← Nat.mul_assoc (_ / _)]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (round_up _ _ (Nat.pow_pos (by decide))))
    rw [scale]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hu)

private theorem run_valid (xs : List (Nat × Nat)) (b : Box) (h : b.valid) :
    (xs.foldl advance b).valid := by
  induction xs generalizing b with
  | nil => exact h
  | cons a xs ih => exact ih _ (advance_valid h a)

private def run (xs : List (Nat × Nat)) : Box := xs.foldl advance ⟨0, 0, 1, 1⟩

/-- The quotient on dropping the lowest s trits of the indicated power. -/
def topDigits (n s p : Nat) : Prop := 2^n / 3^s = p

private theorem certify (xs : List (Nat × Nat)) (r : Nat) {n s p : Nat}
    (hn : (run xs).n = n) (hs : r+(run xs).s = s)
    (lo : p*3^r ≤ (run xs).lo) (hi : (run xs).hi < (p+1)*3^r) :
    topDigits n s p := by
  unfold topDigits
  have h : (run xs).valid := run_valid xs _ ⟨by decide, by decide⟩
  rw [← hn, ← hs, Nat.pow_add]
  apply Nat.div_eq_of_lt_le
  · rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ lo) h.1
  · rw [← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt h.2 (Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by decide)))

set_option maxRecDepth 8192

private def allPlan : List (Nat × Nat) :=
  [(1, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0),
   (1, 24), (0, 108), (1, 109), (1, 107), (1, 109), (1, 108), (0, 107),
   (0, 107), (1, 108), (1, 108), (1, 109), (0, 107), (1, 108), (0, 108),
   (0, 108), (1, 109), (0, 107), (0, 107), (0, 107), (0, 108), (1, 108),
   (1, 107), (0, 108), (0, 108), (0, 107), (1, 107), (1, 109), (0, 107),
   (1, 109), (0, 107), (1, 108), (0, 107), (0, 108), (1, 109), (0, 107),
   (1, 108), (1, 109), (1, 108)]

theorem all_prefix :
    topDigits 28790143261335 18164557993083 17302648688445122872860188051065389107 := by
  exact certify allPlan 29 (by decide) (by decide) (by decide) (by decide)

#print axioms all_prefix

private def evenPlan : List (Nat × Nat) :=
  [(1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0),
   (1, 19), (0, 108), (1, 108), (0, 108), (0, 108), (1, 108), (0, 108),
   (1, 108), (0, 108), (1, 109), (1, 108), (0, 107), (1, 108), (1, 107),
   (1, 109), (1, 108), (0, 108), (1, 108), (0, 108), (0, 107), (0, 107),
   (1, 109), (1, 107), (0, 108), (0, 107), (0, 108), (1, 108), (1, 108),
   (1, 108), (1, 108), (1, 109), (0, 107), (1, 108), (1, 108), (1, 108),
   (0, 108), (1, 109), (0, 108)]

theorem even_prefix :
    topDigits 27665424814010 17454939660278 617016370665188694577828248541125209 := by
  exact certify evenPlan 32 (by decide) (by decide) (by decide) (by decide)

#print axioms even_prefix

private def paperThreePlan : List (Nat × Nat) :=
  [(1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (1, 0), (0, 0),
   (0, 6), (0, 108), (0, 107), (1, 108), (0, 107), (1, 108), (1, 108),
   (0, 107), (1, 108), (1, 108), (0, 108), (0, 108), (0, 108), (0, 107),
   (0, 107), (1, 109), (0, 107), (0, 108), (0, 107), (1, 108), (0, 107),
   (0, 107), (0, 107), (1, 108), (1, 108), (0, 107), (0, 107), (0, 108),
   (1, 108), (0, 107), (1, 107), (0, 108), (1, 108), (1, 108), (0, 107),
   (0, 108), (0, 107), (0, 107), (1, 108), (0, 107), (1, 108), (0, 108),
   (0, 108), (0, 107), (1, 109), (0, 107), (0, 108), (1, 108), (1, 109),
   (1, 108), (1, 108), (1, 107), (1, 109), (0, 107), (1, 107), (1, 109),
   (0, 107), (1, 109), (0, 107), (1, 107), (1, 109), (1, 108), (0, 108),
   (0, 107), (0, 108), (0, 107), (1, 108), (0, 107)]

theorem paperThree_prefix :
    topDigits 26589545242573859173826 16776135227474243430707 175179267281210616671513816 := by
  exact certify paperThreePlan 52 (by decide) (by decide) (by decide) (by decide)

#print axioms paperThree_prefix

end Erdos406.Leading
