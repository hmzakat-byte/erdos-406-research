import Std

/-!
The original leading-digit scan used the six offsets from -1 to 4, encoded by
indices from 0 to 5. We prove that its modular loop visits every exponent
satisfying the two stated rational window inequalities. The sign and size of
the error actually make the two outside offsets redundant. The analytic
logarithm estimates and the actual scan remain separate checks.
-/

namespace Erdos406.Leading

def Q : Nat := 83130157078217
def p : Nat := 52449289519716
def inv : Nat := 18340740190704
def D : Nat := 2^28

/-- Fixed point denominator for the enclosure of log base three of two. -/
def S : Nat := 2^128

/-- The lower numerator at scale S. The upper numerator is a + 1. -/
def a : Nat := 214694269906139964571946863620261224770

theorem inverse : (p * inv) % Q = 1 ∧ inv < Q := by decide

/-- Both rational endpoints lie strictly within 1/Q² of p/Q. -/
theorem rotation_precision :
    (p*Q-1)*S < a*Q*Q ∧ (a+1)*Q*Q < (p*Q+1)*S := by decide

/-- At either endpoint the error p - Qα is positive and less than 1/(8Q). -/
theorem rotation_direction :
    Q*(a+1) < p*S ∧ 8*Q*(p*S - Q*a) < S := by decide

/-- The modular loop starts with the offset -1 and advances by one inverse. -/
def visit (j : Nat) : Nat → Nat
  | 0 => ((j + Q - 1) % Q * inv) % Q
  | t+1 =>
      let y := visit j t + inv
      if Q ≤ y then y - Q else y

private theorem one_step {u v q : Nat} (hu : u < q) (hv : v < q) :
    (if q ≤ u + v then u + v - q else u + v) = (u + v) % q := by
  split
  · have hq : q ≤ u + v := by assumption
    rw [Nat.mod_eq_sub_mod hq, Nat.mod_eq_of_lt (show u + v - q < q by omega)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem visit_eq (j t : Nat) :
    visit j t = (j + Q - 1 + t) * inv % Q := by
  induction t with
  | zero => rw [visit, Nat.add_zero, Nat.mod_mul_mod]
  | succ t ih =>
    rw [visit, ih, ← Nat.add_assoc, Nat.add_mul _ 1 inv, Nat.one_mul, ← Nat.mod_add_mod]
    exact one_step (Nat.mod_lt _ (show Q > 0 by decide)) inverse.2

/-- Recover the exponent even if the offset crosses residue zero. -/
theorem visit_recovers (n d j t : Nat) (hn : n < Q)
    (ht : p*n + 1 = d*Q + j + t) :
    visit j t = n := by
  have hq : 0 < Q := by decide
  have he : j + Q - 1 + t + d*Q = p*n + Q := by omega
  rw [visit_eq, ← Nat.mod_mul_mod, ← Nat.add_mul_mod_self_right (j + Q - 1 + t) d Q,
      he, Nat.add_mod_right, Nat.mod_mul_mod, Nat.mul_comm p n,
      Nat.mul_assoc, ← Nat.mul_mod_mod, inverse.1, Nat.mul_one, Nat.mod_eq_of_lt hn]

/--
For the intended application d is the integer part of n log₃ 2 and
J = I + ⌊Vz/D⌋. The two hypotheses follow by substituting the upper and
lower rational endpoints of log₃ 2 into J - 1 < Q(n log₃ 2 - d) < J + 67/20.
Since the rotation error is nonnegative and below 1/8, the integer
p*n - d*Q lies between J and J+3. Index t encodes offset t-1.
-/
theorem offsets (n d J : Nat) (hn : n < Q)
    (lo : S*Q*d + S*J < Q*(a+1)*n + S)
    (hi : 20*(Q*a*n) < 20*(S*Q*d + S*J) + 67*S) :
    ∃ t : Nat, (1 ≤ t ∧ t ≤ 4) ∧ p*n + 1 = d*Q + J + t := by
  refine ⟨p*n + 1 - (d*Q + J), ⟨?_, ?_⟩, ?_⟩ <;> unfold Q S a p at * <;> omega

/-- Only the middle four iterations are needed for this particular rotation. -/
theorem interior_coverage (n d J : Nat) (hn : n < Q)
    (lo : S*Q*d + S*J < Q*(a+1)*n + S)
    (hi : 20*(Q*a*n) < 20*(S*Q*d + S*J) + 67*S) :
    ∃ t : Nat, (1 ≤ t ∧ t ≤ 4) ∧ visit J t = n := by
  obtain ⟨t, hlt, he⟩ := offsets n d J hn lo hi
  exact ⟨t, hlt, visit_recovers n d J t hn he⟩

/-- Every such window hit occurs among the six modular candidates. -/
theorem leading_coverage (n d I V z : Nat) (hn : n < Q)
    (lo : S*Q*d + S*(I + V*z/D) < Q*(a+1)*n + S)
    (hi : 20*(Q*a*n) < 20*(S*Q*d + S*(I + V*z/D)) + 67*S) :
    ∃ t : Nat, t < 6 ∧ visit (I + V*z/D) t = n := by
  obtain ⟨t, hlt, he⟩ := interior_coverage n d (I + V*z/D) hn lo hi
  exact ⟨t, by omega, he⟩

/-- Four-candidate loop starting at J, advancing by the same modular inverse. -/
def fourVisit (j : Nat) : Nat → Nat
  | 0 => j * inv % Q
  | t+1 =>
      let y := fourVisit j t + inv
      if Q ≤ y then y - Q else y

theorem fourVisit_eq (j t : Nat) : fourVisit j t = visit j (t+1) := by
  induction t with
  | zero =>
    have hq : 0 < Q := by decide
    have he : j + Q - 1 + (0 + 1) = j + Q := by omega
    rw [fourVisit, visit_eq, he, ← Nat.mod_mul_mod (j + Q), Nat.add_mod_right,
        Nat.mod_mul_mod]
  | succ t ih =>
    rw [fourVisit, ih]
    conv => rhs; rw [visit]

/-- Starting directly at J and taking only offsets 0, 1, 2, 3 preserves coverage. -/
theorem four_coverage (n d I V z : Nat) (hn : n < Q)
    (lo : S*Q*d + S*(I + V*z/D) < Q*(a+1)*n + S)
    (hi : 20*(Q*a*n) < 20*(S*Q*d + S*(I + V*z/D)) + 67*S) :
    ∃ t : Nat, t < 4 ∧ fourVisit (I + V*z/D) t = n := by
  obtain ⟨t, hlt, he⟩ := interior_coverage n d (I + V*z/D) hn lo hi
  refine ⟨t-1, by omega, ?_⟩
  rw [fourVisit_eq, Nat.sub_add_cancel hlt.1, he]

#print axioms inverse
#print axioms rotation_precision
#print axioms rotation_direction
#print axioms visit_eq
#print axioms visit_recovers
#print axioms offsets
#print axioms interior_coverage
#print axioms leading_coverage
#print axioms fourVisit_eq
#print axioms four_coverage

end Erdos406.Leading
