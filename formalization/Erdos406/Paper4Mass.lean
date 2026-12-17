import Erdos406.Paper4MassOrthogonality

/-! The exact nonzero spectral mass used in Paper 4. -/

open Finset
open scoped BigOperators

namespace Erdos406

open Paper4MassAux

theorem tri_nonzero_mass (m q : ℕ) (_hm : 1 ≤ m) (hq : 1 ≤ q) :
    (∑ t ∈ (Finset.range q).erase 0, triFourierNorm m q t) =
      ((m % q : ℕ) : ℝ) * ((q - m % q : ℕ) : ℝ) / (m : ℝ) := by
  let d := m % q
  have hq' : 0 < q := hq
  have hd : d < q := Nat.mod_lt m hq'
  have hz : (0 : ℕ) ∈ range q := mem_range.mpr hq'
  have hreduced (t : ℕ) (ht : t ∈ (range q).erase 0) :
      triFourierNorm m q t = ‖amplitude q d t‖^2 / (m : ℝ) := by
    change ‖amplitude q m t‖^2 / (m : ℝ) = _
    rw [amplitude_reduce q m t hq' (mem_range.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1]
  have he := complete_energy q d hq' hd.le
  have hs := sum_erase_add (range q) (fun t => ‖amplitude q d t‖^2) hz
  dsimp only at hs
  rw [amplitude_zero, Complex.norm_natCast, he] at hs
  rw [sum_congr rfl hreduced, ← sum_div]
  change (∑ t ∈ (range q).erase 0, ‖amplitude q d t‖^2) / (m : ℝ) =
    (d : ℝ) * ((q-d : ℕ) : ℝ) / (m : ℝ)
  rw [Nat.cast_sub hd.le]
  congr 1
  linear_combination hs

#print axioms tri_nonzero_mass

end Erdos406
