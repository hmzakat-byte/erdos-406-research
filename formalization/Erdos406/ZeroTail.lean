import Std

/-!
Kernel checks for the zero-tail calculation. The witness proofs need only
Lean's standard library. The last theorem lists every scan input explicitly.
Trit indices start at zero on the right.
-/

namespace Erdos406.ZeroTail

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Binary exponentiation with an explicit number of bits. -/
private def residue (q : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % q
  | b + 1, n =>
    let r := residue q b (n / 2)
    (r * r % q * 2^(n % 2)) % q

private theorem residue_eq (q b n : Nat) (size : n < 2^b) :
    residue q b n = 2^n % q := by
  induction b generalizing n with
  | zero =>
    rw [Nat.pow_zero] at size
    have hn : n = 0 := by omega
    subst n
    rfl
  | succ b ih =>
    rw [Nat.pow_succ] at size
    have hs : n / 2 < 2^b := by omega
    have hp : (2 : Nat)^n = 2^(n / 2) * 2^(n / 2) * 2^(n % 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact congrArg (fun e : Nat => (2 : Nat)^e) (by omega)
    rw [residue, ih _ hs, hp]
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

def trit (x j : Nat) : Nat := x / 3^j % 3

private theorem trit_mod (x : Nat) {i k : Nat} (h : i < k) :
    trit x i = trit (x % 3^k) i := by
  unfold trit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 3^k),
      ← Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 h)]

def FirstTwo (n i : Nat) : Prop :=
  trit (2^n) i = 2 ∧ ∀ j < i, trit (2^n) j ≠ 2

private theorem certify {n i : Nat} (bits x : Nat) (size : n < 2^bits)
    (rem : residue (3^(i+1)) bits n = x)
    (hit : trit x i = 2) (low : ∀ j : Fin i, trit x j.val ≠ 2) :
    FirstTwo n i := by
  rw [residue_eq _ _ _ size] at rem
  constructor
  · rw [trit_mod _ (Nat.lt_succ_self i), rem]
    exact hit
  · intro j hj
    rw [trit_mod _ (show j < i+1 by omega), rem]
    exact low ⟨j, hj⟩

def multiplier : Nat := 521449968275774
def witness : Nat := 3^86 * multiplier

/-- The selected reference is zero, the exact scale is 86, and the two
ternary lengths are 31 and 117. -/
theorem witness_parameters :
    witness % 27 = 0 ∧ witness % 2 = 0 ∧ multiplier % 3 ≠ 0 ∧
    3^30 ≤ multiplier ∧ multiplier < 3^31 ∧
    3^116 ≤ witness ∧ witness < 3^117 ∧
    189 = 86 + 103 ∧ 189 = 117 + 72 := by decide +kernel

/-- Both stopping bounds are attained by one exponent. -/
theorem witness_first_two : FirstTwo witness 189 := by
  apply certify 186
    3001196020740746445733695148000733541897927148765714499930153673037476752690612838341977042
  all_goals decide +kernel

/-- An independent check of the first hit in the m + 53 example. -/
theorem paired_first_two : FirstTwo (8 + 3^30 * 7332976262) 104 := by
  apply certify 81 85228198111384328573047408407304433723507144336602
  all_goals decide +kernel

/-- A 30-trit exponent refutes the proposed three-length analogue. -/
theorem three_lengths_fail :
    3^29 ≤ (201015414581294 : Nat) ∧ (201015414581294 : Nat) < 3^30 ∧
    FirstTwo 201015414581294 98 ∧ 3 * 30 < 98 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  apply certify 48 133943571177795864645693222937495799775843889969
  all_goals decide +kernel

def HitThrough (n d : Nat) : Prop := ∃ i ≤ d, trit (2^n) i = 2

/-- Conditional reduction for any normalized candidate. The small-length,
stopping and paired search bounds are premises, not kernel enumerations.
Here w and v are the two difference weights and e is the best recoding cost. -/
theorem survivor_from_scans {n m k w v e : Nat}
    (small : m ≤ 24 → HitThrough n (4*m - 1))
    (stop : k ≤ 32 → HitThrough n (m + 72))
    (paired : w ≤ 11 ∨ v ≤ 11 ∨ e ≤ 9 → HitThrough n (m + 53))
    (survives : ¬ HitThrough n (4*m - 1)) :
    25 ≤ m ∧ 33 ≤ k ∧ 12 ≤ w ∧ 12 ≤ v ∧ 10 ≤ e := by
  have hm : 25 ≤ m := Nat.lt_of_not_ge (fun h => survives (small h))
  have hk : ¬ k ≤ 32 := by
    intro h
    obtain ⟨i, hi, hit⟩ := stop h
    exact survives ⟨i, by omega, hit⟩
  have he : ¬ (w ≤ 11 ∨ v ≤ 11 ∨ e ≤ 9) := by
    intro h
    obtain ⟨i, hi, hit⟩ := paired h
    exact survives ⟨i, by omega, hit⟩
  omega

#print axioms witness_parameters
#print axioms witness_first_two
#print axioms paired_first_two
#print axioms three_lengths_fail
#print axioms survivor_from_scans

end Erdos406.ZeroTail
