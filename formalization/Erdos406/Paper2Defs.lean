import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Constants of Paper 2, using the final uniform pair in 02-balance.md. -/

namespace Erdos406.Paper2

noncomputable section

def A : ℝ := 3.1881
def U : ℝ := 2.68284
def T : ℝ := 2.68814
def Z : ℝ := 2.624
def J : ℝ := U * T / Z
def rho : ℝ := Z * T / J ^ 2
def tau : ℝ := U * T ^ 2 / A ^ 3
def alpha : ℝ := Real.log 2 / Real.log 3
def c : ℝ := 1 - alpha
def p : ℝ := 6 / 5
def bigDenomExponent : ℝ := (1 / 5 : ℝ) * (Real.log ((2.68284 : ℝ) * 2.68814 ^ 2) / Real.log 3)
def u : ℝ := (1 - c * p - bigDenomExponent) / (1 - alpha / 2)
def gamma : ℝ := 1 - c * (p + u)
def b : ℝ := 2 * Real.log (3 * rho) / Real.log ((9 / 4 : ℝ) * J * rho ^ 2)

end
end Erdos406.Paper2
