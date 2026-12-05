import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace Band

/-- Cubing advances the first nonconstant ternary digit by exactly one. -/
theorem lift (i : ℕ) :
    ∃ k : ℕ, 4^(3^i) = 1 + 3^(i+1) * (1 + 3*k) := by
  induction i with
  | zero => exact ⟨0,by norm_num⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    let t := 1 + 3*k
    let b := 3^i
    refine ⟨k + b*t^2 + b^2*t^3, ?_⟩
    rw [pow_succ 3 i, pow_mul, hk]
    simp only [pow_succ]
    dsimp [b,t]
    ring

/-- The inclusive upper endpoint of the new band. -/
theorem endpoint (i : ℕ) :
    (2^(4*3^i) / 3^(i+1)) % 3 = 2 := by
  obtain ⟨k,h⟩ := lift i
  let q := 3^(i+1)
  let z := 2*k + 3^i*(1+3*k)^2
  have e : (2:ℕ)^(4*3^i) = 1 + q * (2+3*z) := by
    calc
      _ = (4^(3^i))^2 := by
        rw [← pow_mul, show (4:ℕ) = 2^2 from rfl, ← pow_mul]
        congr 1
        ring
      _ = _ := by
        rw [h]
        dsimp [q,z]
        rw [pow_succ]
        ring
  change (_ / q) % 3 = 2
  have hq : 1 < q := by
    dsimp [q]
    rw [pow_succ]
    have : 0 < (3:ℕ)^i := by positivity
    omega
  rw [e, Nat.add_mul_div_left _ _ (by omega : 0 < q), Nat.div_eq_of_lt hq]
  omega

/-- The cubic formula has a remainder divisible by the fourth power,
    with no size or sign assumptions on the base increment. -/
theorem cubic (a : ℤ) (u : ℕ) :
    ∃ r : ℤ, (1+a)^u =
      1 + u*a + (u.choose 2 : ℤ)*a^2 + (u.choose 3 : ℤ)*a^3 + a^4*r := by
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨(u.choose 3 : ℤ) + r*(1+a), ?_⟩
    rw [pow_succ, h, Nat.choose_succ_succ u 1, Nat.choose_succ_succ u 2,
      Nat.choose_one_right]
    push_cast
    ring

/-- Solving the affine middle digits. Congruences are supplied as
    equalities with witnesses for multiples of the modulus. -/
theorem lookup {B M a b inv u w W y v l z r s t h i j : ℤ}
    (hb : 0 < B) (_hm : 0 < M)
    (eq : a+b*u = w+B*W+B*M*r)
    (invEq : inv*b = 1+B*M*s)
    (yEq : inv*(w-a) = y+B*M*t)
    (split : y = v+B*h)
    (start : h = -l+M*i)
    (tab : inv*W = z+M*j)
    (hu : 0 ≤ u ∧ u < B*M)
    (hv : 0 ≤ v ∧ v < B) :
    u = v+B*((z-l)%M) := by
  let c := i+j+t+inv*r-s*u
  have e : u = v+B*(z-l+M*c) := by
    dsimp [c]
    linear_combination inv*eq - u*invEq + yEq + split + B*start + B*tab
  have lo : 0 ≤ z-l+M*c := by
    by_contra hn
    have h' : z-l+M*c ≤ -1 := by omega
    have g := mul_le_mul_of_nonneg_left h' hb.le
    linarith
  have hi : z-l+M*c < M := by
    by_contra hn
    have g := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hb.le
    linarith
  have zmod := Int.emod_eq_of_lt lo hi
  rw [mul_comm M c, Int.add_mul_emod_self] at zmod
  rw [zmod, mul_comm c M]
  exact e

/-- Linking the actual powered value to the table lookup.
    If the middle block is w+B*W, its exponent parameter must be the
    value reconstructed from the circular table. Here Q=B*M*q and
    the remaining hypotheses encode the inverse and the quotient splits. -/
theorem middle {B M Q q x lo a g inv w W y v l z s t h i j p : ℤ}
    {u : ℕ}
    (hb : 0 < B) (hm : 0 < M) (hq : 0 < Q) (divQ : Q = B*M*q)
    (base : x = lo + Q*a)
    (digits : x*(1+Q*g)^u = lo+Q*(w+B*W+B*M*p))
    (invEq : inv*(x*g) = 1+B*M*s)
    (yEq : inv*(w-a) = y+B*M*t)
    (split : y = v+B*h)
    (start : h = -l+M*i)
    (tab : inv*W = z+M*j)
    (hu : 0 ≤ (u:ℤ) ∧ (u:ℤ) < B*M)
    (hv : 0 ≤ v ∧ v < B) :
    (u:ℤ) = v+B*((z-l)%M) := by
  obtain ⟨r,hr⟩ := cubic (Q*g) u
  let d : ℤ := x*((u.choose 2 : ℤ)*g^2 + (u.choose 3 : ℤ)*Q*g^3 + Q^2*g^4*r)
  have e : a+x*g*u+Q*d = w+B*W+B*M*p := by
    apply Int.eq_of_mul_eq_mul_left (ne_of_gt hq)
    dsimp [d]
    linear_combination digits - x*hr - base
  have eq : a+x*g*u = w+B*W+B*M*(p-q*d) := by
    rw [divQ] at e
    linear_combination e
  exact lookup hb hm eq invEq yEq split start tab hu hv

/-- Four bins cover a window of three bin widths, even if it starts
    within a bin. The caller copies the initial bins for wraparound. -/
theorem bins {b l t : ℕ} (hb : 0 < b) (ht : t < 3*b) :
    l/b ≤ (l+t)/b ∧ (l+t)/b < l/b+4 := by
  refine ⟨Nat.div_le_div_right (by omega), (Nat.div_lt_iff_lt_mul hb).2 ?_⟩
  have g := Nat.mod_add_div l b
  have h := Nat.mod_lt l hb
  nlinarith

/-- If an exact scaled position is in tick e, and the computed one
    underestimates by less than one tick, only e or e-1 is needed.
    This is before taking the circular residue. -/
theorem guard {p e X A den : ℤ} (hd : 0 < den)
    (h : e*den ≤ X ∧ X < (e+1)*den)
    (a : p*den ≤ A ∧ A < (p+1)*den)
    (err : A ≤ X ∧ X < A+den) : p=e ∨ p=e-1 := by
  have lo : e-1 ≤ p := by
    by_contra hn
    have f := mul_le_mul_of_nonneg_right (show p ≤ e-2 by omega) hd.le
    linarith
  have hi : p ≤ e := by
    by_contra hn
    have f := mul_le_mul_of_nonneg_right (show e+1 ≤ p by omega) hd.le
    linarith
  omega

theorem precision :
    (1+3^18+3^16 : ℕ) * 2^18 < 2^64 ∧
    (1+3^18+3^36+3^54 : ℕ) * 2^18 < 2^120 := by decide

theorem last_digit :
    (2^(11817250826203334794572 : ℕ) / 3^46) % 3 = (2:ℕ) := by
  have h := endpoint 45
  rw [show (4:ℕ)*3^45 = 11817250826203334794572 by decide, show (45:ℕ)+1 = 46 by decide] at h
  exact h

#print axioms lift
#print axioms endpoint
#print axioms last_digit
#print axioms cubic
#print axioms lookup
#print axioms middle
#print axioms bins
#print axioms guard
#print axioms precision
end Band
