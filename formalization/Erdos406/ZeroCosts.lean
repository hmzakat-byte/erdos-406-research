import Std

/-! A kernel check of both signed weights and all nine recodings for the
paired example. Only the lowest 21 trits of the quotient matter. -/

namespace Erdos406.ZeroTail

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def pairedU : Nat := 7332976262
def pairedN : Nat := 8 + 3^30 * pairedU
def powerBlock (n : Nat) : Nat := (2^n / 3^31) % 3^21
local notation "pairedBlock" => powerBlock pairedN

/-- Adding the word of k ones shifts balanced digits −1, 0, 1 to 0, 1, 2.
Reduction modulo 3^k discards all higher digits. -/
def shiftedWeight (k : Nat) (v : Int) : Nat :=
  let m := (3 : Nat)^k
  let z := ((v + ((m-1)/2 : Nat)) % (m : Int)).toNat
  ((List.range k).filter (fun i => z / 3^i % 3 != 1)).length

/-- The input block y must be clean. The images of 0 and 1 are b and c. -/
def recodingCost (k u y : Nat) (b c : Fin 3) : Nat :=
  ((List.range k).filter (fun i =>
    u / 3^i % 3 != (if y / 3^i % 3 = 0 then b.val else c.val))).length

-- Compute the power by modular squaring before taking the quotient.
private def rem52 : Nat → Nat → Nat
  | 0, _ => 1
  | b+1, n =>
    let x := rem52 b (n/2)
    (x*x % 3^52 * 2^(n%2)) % 3^52

private theorem rem52_eq (b n : Nat) (h : n < 2^b) :
    rem52 b n = 2^n % 3^52 := by
  induction b generalizing n with
  | zero =>
    have : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst n
    rfl
  | succ b ih =>
    rw [Nat.pow_succ] at h
    have hs : n / 2 < 2^b := by omega
    have hp : (2 : Nat)^n = 2^(n / 2) * 2^(n / 2) * 2^(n % 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact congrArg (fun e : Nat => (2 : Nat)^e) (by omega)
    rw [rem52, ih _ hs, hp]
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem paired_parameters :
    pairedN % 27 = 8 ∧ pairedN % 2 = 0 ∧ pairedU % 3 ≠ 0 ∧
    3^20 ≤ pairedU ∧ pairedU < 3^21 ∧ 3^50 ≤ pairedN ∧ pairedN < 3^51 ∧
    104 = 51 + 53 := by decide +kernel

private theorem block_eq (n : Nat) (hn : n < 2^81) :
    powerBlock n = rem52 81 n / 3^31 := by
  unfold powerBlock
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add, rem52_eq _ _ hn]

theorem paired_block : pairedBlock = 172248211 := by
  exact (block_eq pairedN (by decide +kernel)).trans (by decide +kernel)

theorem paired_costs :
    (∀ i : Fin 21, pairedBlock / 3^i.val % 3 < 2) ∧
    shiftedWeight 21 ((pairedBlock : Int) - pairedU) = 12 ∧
    shiftedWeight 21 (2 * ((pairedBlock : Int) - pairedU)) = 11 ∧
    recodingCost 21 pairedU pairedBlock 0 2 = 9 ∧
    (∀ b c : Fin 3, 9 ≤ recodingCost 21 pairedU pairedBlock b c) := by
  rw [paired_block]
  decide +kernel

#print axioms paired_parameters
#print axioms paired_block
#print axioms paired_costs

end Erdos406.ZeroTail
