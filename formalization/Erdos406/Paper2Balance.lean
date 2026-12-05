import Erdos406.Paper2Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos406.Paper2

theorem balance : gamma = bigDenomExponent + alpha * u / 2 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ha : alpha < 1 := by
    unfold alpha
    rw [div_lt_iff₀ hlog, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hden : 0 < 1 - alpha / 2 := by linarith
  have heq : u * (1 - alpha / 2) = 1 - c * p - bigDenomExponent := by
    unfold u
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  unfold gamma
  unfold c at heq ⊢
  nlinarith only [heq]

#print axioms balance

end Erdos406.Paper2
