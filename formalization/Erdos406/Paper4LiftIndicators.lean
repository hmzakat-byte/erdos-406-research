import Erdos406.Paper4Lifts
import Erdos406.Paper4Smoothing

open scoped BigOperators

namespace Erdos406

open Classical in
private theorem clean4Nat (k s : ℕ) :
    clean4 k (s : ℤ) = if bad k (2*s) then 1 else 0 := by
  have hm : ((s : ℤ) % (3 : ℤ)^k).toNat = s % 3^k := by
    have hCast := Int.natCast_emod s ((3 : ℕ)^k)
    rw [Int.natCast_pow] at hCast
    simpa only [Int.toNat_natCast] using congrArg Int.toNat hCast.symm
  rw [clean4, hm, ← p4_reduceEvenBad k s]

theorem quartic_clean_lift (k s : ℕ) :
    ∑ d ∈ Finset.range 3, clean4 (k+1) ((s : ℤ) + (d : ℤ)*(3 : ℤ)^k) =
      2 * clean4 k (s : ℤ) := by
  classical
  calc
    _ = ∑ d ∈ Finset.range 3, if bad (k+1) (2*(s+d*3^k)) then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hcast : ((s+d*3^k : ℕ) : ℤ) = (s : ℤ) + (d : ℤ) * (3 : ℤ)^k := by
        push_cast
        rfl
      rw [← hcast, clean4Nat]
    _ = (((Finset.range 3).filter (fun d => bad (k+1) (2*(s+d*3^k)))).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [quartic_clean_lifts, clean4Nat]
      split_ifs <;> norm_num

end Erdos406

#print axioms Erdos406.quartic_clean_lift
