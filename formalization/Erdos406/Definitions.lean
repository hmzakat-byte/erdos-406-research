import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity

open scoped BigOperators

namespace Erdos406

def ternaryDigit (x i : ℕ) : ℕ := x / 3^i % 3
def hasTwoThrough (n k : ℕ) : Prop := ∃ i ≤ k, ternaryDigit (2^n) i = 2
def exception (n : ℕ) : Prop := n = 0 ∨ n = 2 ∨ n = 8
def clean (n : ℕ) : Prop := ∀ i, ternaryDigit (2^n) i ≠ 2

def signedResidue (k : ℕ) (a : ℤ) : ℤ :=
  (-2 : ℤ)^((a % (3 : ℤ)^k).toNat) % (3 : ℤ)^k
def signedDigit (a : ℤ) (i : ℕ) : ℤ := signedResidue (i+1) a / (3 : ℤ)^i % 3
def signedHit (h : ℤ) (k : ℕ) : Prop := ∃ i ≤ k, signedDigit h i = 2
def fiveOffsets (h : ℤ) : Prop := h = -3 ∨ h = -1 ∨ h = 0 ∨ h = 2 ∨ h = 8

noncomputable section

def quadRho : ℝ := 79705 / 100000
def quarticD : ℝ := 3 * Real.sqrt quadRho
def quarticAlpha : ℝ := Real.log (3/2) / Real.log quarticD
def quarticDepth (N : ℕ) : ℕ := ⌊Real.log (N : ℝ) / Real.log quarticD⌋₊
def bad (k n : ℕ) : Prop := ∀ j < k + 1, (2^n / 3^j) % 3 ≠ 2

open Classical in
noncomputable def unresolved (k start N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => bad k (start+i))).card

def f4 (x : ℝ) : ℝ :=
  let u := min x (1-x)
  1 + (8159/10000 : ℝ)*u - (6796/10000 : ℝ)*u^2
    - (2699/10000 : ℝ)*u^3 + (1321/10000 : ℝ)*u^4

def child (x : ℝ) (d : Fin 3) : ℝ := (x + (d.val : ℝ))/3

def weightBound : Prop :=
  ∀ (x : ℝ), x ∈ Set.Icc (0:ℝ) 1 → ∀ (i j : Fin 3), i ≠ j →
    |Real.cos (Real.pi * child x i)| * f4 (child x i) +
    |Real.cos (Real.pi * child x j)| * f4 (child x j) ≤ 2*quadRho*f4 x

def p4A : ℝ := 2 * Real.sqrt quadRho
def p4Beta : ℝ := f4 (1/3) / (2*quadRho)

open Classical in
noncomputable def clean4 (k : ℕ) (s : ℤ) : ℝ :=
  if bad k (2 * (s % ((3 : ℤ)^k)).toNat) then 1 else 0

def triangleCleanTotal (k m : ℕ) (center : ℤ) : ℝ :=
  (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
    clean4 k (center + (a : ℤ) - (b : ℤ))) / (m : ℝ)

def triBound : Prop :=
  ∀ (k m : ℕ) (center : ℤ), 1 ≤ m →
    |triangleCleanTotal k m center - (m : ℝ)*(2/3 : ℝ)^k| <
      (794/1000 : ℝ)*p4A^k

def cExp (q : ℕ) (u : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) / (q : ℂ))

def primitive (k : ℕ) (t : ℤ) : ℂ :=
  ∑ s ∈ Finset.range (3^k), (clean4 k (s : ℤ) : ℂ) * cExp (3^k) (t * (s : ℤ))

def triFourierNorm (m q t : ℕ) : ℝ :=
  ‖∑ a ∈ Finset.range m, cExp q ((t : ℤ) * (a : ℤ))‖^2 / (m : ℝ)

def weightedTree (sel : List Bool → Fin 2 → Fin 3) :
    ℕ → List Bool → ℝ → ℝ
  | 0, _, _ => 1
  | k+1, p, x =>
    |Real.cos (Real.pi * child x (sel p 0))| *
        weightedTree sel k (false::p) (child x (sel p 0)) +
    |Real.cos (Real.pi * child x (sel p 1))| *
        weightedTree sel k (true::p) (child x (sel p 1))

end
end Erdos406
