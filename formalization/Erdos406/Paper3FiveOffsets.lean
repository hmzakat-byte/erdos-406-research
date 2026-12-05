import Erdos406.Paper3Intervals
import Mathlib.Data.Nat.GCD.Basic

namespace Erdos406

set_option maxRecDepth 2000 in
private theorem stable_cubing (j : ℕ) (hj : 5 ≤ j) :
    ∃ z : ℤ, (-2 : ℤ)^(3^j) = 1 + (3:ℤ)^(j+1)*(332+729*z) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = 5+k := ⟨j-5, by omega⟩
  clear hj
  induction k with
  | zero =>
      let a : ℤ := (-2:ℤ)^243
      let z : ℤ := (a-1-729*332)/(729*729)
      exact ⟨z, by norm_num [z, a]⟩
  | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      let b : ℤ := 3^k
      let w : ℤ := 332+729*z
      have hq : (3:ℤ)^(5+k+1) = 729*b := by
        rw [show 5+k+1 = 6+k by omega, pow_add]
        rfl
      refine ⟨z+b*w^2+243*b^2*w^3, ?_⟩
      rw [show 5+(k+1) = (5+k)+1 by omega, pow_succ (3:ℕ) (5+k),
        pow_mul, hz, hq, pow_succ (3:ℤ) (5+k+1), hq]
      dsimp [w]
      ring

private theorem q_eq_mul (j : ℕ) :
    (3:ℤ)^(j+1)*243 = (3:ℤ)^(j+6) := by
  rw [show j+6 = (j+1)+5 by omega, pow_add (3:ℤ) (j+1) 5]
  rfl

private theorem quote_digit (n j t l : ℕ) (b : ℤ)
    (hb : 0 ≤ b ∧ b < (3:ℤ)^(j+1)) (hl : l < 5)
    (hm : Int.ModEq ((3:ℤ)^(j+6)) ((2:ℤ)^n) (b+(3:ℤ)^(j+1)*t))
    (htrit : t/3^l %3=2) : hasTwoThrough n (j+5) := by
  let i := j+1+l
  let B := b.toNat
  have hB : (B:ℤ) = b := Int.toNat_of_nonneg hb.1
  have hBlt : B < (3:ℕ)^(j+1) := by
    have h := hb.2
    rw [← hB] at h
    exact_mod_cast h
  have hmNat : Nat.ModEq (3^(j+6)) (2^n) (B+3^(j+1)*t) := by
    have h := hm.eq
    rw [← hB] at h
    exact_mod_cast h
  have hmSmall := hmNat.of_dvd (Nat.pow_dvd_pow 3 (show i+1 ≤ j+6 by dsimp [i]; omega))
  have hsame := congrArg (· / (3:ℕ)^i) (show
    (2:ℕ)^n % 3^(i+1) = (B+3^(j+1)*t)%3^(i+1) from hmSmall)
  have hdigit : (2:ℕ)^n / 3^i % 3 = (B+3^(j+1)*t)/3^i%3 := by
    simpa only [pow_succ (3:ℕ) i, Nat.mod_mul_right_div_self] using hsame
  refine ⟨i, by dsimp [i]; omega, ?_⟩
  unfold ternaryDigit
  rw [hdigit, show (3:ℕ)^i = 3^(j+1)*3^l by exact pow_add ..,
    ← Nat.div_div_eq_div_mul,
    show B+(3:ℕ)^(j+1)*t = B+t*3^(j+1) by ring,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hBlt, Nat.zero_add]
  exact htrit

private theorem large_q (j : ℕ) (hj : 76 ≤ j) :
    (256:ℤ) < 3^(j+1) := by
  exact_mod_cast (lt_of_lt_of_le (by decide : (256:ℕ) < 3^6)
    (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 6 ≤ j+1 by omega)))

private theorem positive_offset (n j s l : ℕ) (hj : 76 ≤ j)
    (hn : n = 2*3^j+s) (hs : s ≤ 8) (hl : l < 5)
    (hd : (664*2^s)/(3^l)%3=2) : hasTwoThrough n (j+5) := by
  obtain ⟨z, hz⟩ := stable_cubing j (by omega)
  let q : ℤ := 3^(j+1)
  let Q : ℤ := 3^(j-4)
  have hq : q = 243*Q := by
    dsimp [q, Q]
    rw [show j+1 = 5+(j-4) by omega, pow_add]
    rfl
  have hod : Odd ((3:ℕ)^j) := (by decide : Odd (3:ℕ)).pow
  have hx : (2:ℤ)^n = (2:ℤ)^s*((-2:ℤ)^(3^j))^2 := by
    rw [hn, pow_add, mul_comm 2 (3^j), pow_mul, hod.neg_pow]
    ring
  have hmod : Int.ModEq (q*243) ((2:ℤ)^n)
      ((2:ℤ)^s+q*(664*(2:ℤ)^s)) := by
    rw [Int.modEq_iff_dvd, hx, hz]
    refine ⟨-((2:ℤ)^s)*(6*z+Q*(332+729*z)^2), ?_⟩
    change (2:ℤ)^s+q*(664*(2:ℤ)^s) - (2:ℤ)^s*(1+q*(332+729*z))^2 =
      q*243*(-((2:ℤ)^s)*(6*z+Q*(332+729*z)^2))
    rw [hq]
    ring
  have hb : (0:ℤ) ≤ 2^s ∧ (2:ℤ)^s < q := by
    refine ⟨by positivity, lt_of_le_of_lt ?_ (large_q j hj)⟩
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs)
  have hm : Int.ModEq ((3:ℤ)^(j+6)) ((2:ℤ)^n)
      ((2:ℤ)^s+(3:ℤ)^(j+1)*((664*2^s : ℕ):ℤ)) := by
    rw [← q_eq_mul]
    push_cast
    exact hmod
  exact quote_digit n j (664*2^s) l ((2:ℤ)^s) hb hl hm hd

private theorem negative_offset (n j k t l : ℕ) (a : ℤ)
    (hj : 76 ≤ j) (hn : n+k = 3^j) (hk : 0 < k)
    (ha : 1 ≤ a ∧ a ≤ (2:ℤ)^k)
    (hdiv : (2:ℤ)^k ∣ a*3^(j+1)-1)
    (hcoef : Int.ModEq 243 (a+(2:ℤ)^k*t) (-332))
    (hl : l<5) (hd : t/3^l%3=2) : hasTwoThrough n (j+5) := by
  let q : ℤ := 3^(j+1)
  let d : ℤ := 2^k
  let b : ℤ := (a*q-1)/d
  have hq : 0 < q := by dsimp [q]; positivity
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hae : q ≤ a*q := by simpa using mul_le_mul_of_nonneg_right ha.1 hq.le
  have hbe : d*b = a*q-1 := by
    dsimp [b]
    rw [mul_comm d, Int.ediv_mul_cancel_of_dvd hdiv]
  have hblt : b < q := by
    have hqad := mul_le_mul_of_nonneg_right ha.2 hq.le
    apply (Int.ediv_lt_iff_lt_mul hdpos).2
    nlinarith
  have hb0 : 0 ≤ b := Int.ediv_nonneg (by omega : 0 ≤ a*q-1) hdpos.le
  obtain ⟨z,hz⟩ := stable_cubing j (by omega)
  have hod : Odd ((3:ℕ)^j) := (by decide : Odd (3:ℕ)).pow
  have hprod : d*(2:ℤ)^n = -((-2:ℤ)^(3^j)) := by
    dsimp [d]
    rw [← pow_add, show k+n = 3^j by omega, hod.neg_pow, neg_neg]
  have hscale : Int.ModEq (q*243) (d*(2:ℤ)^n) (-1+q*(-332)) := by
    rw [Int.modEq_iff_dvd, hprod, hz]
    refine ⟨3*z, ?_⟩
    change (-1+q*(-332)) - (-(1+q*(332+729*z))) = q*243*(3*z)
    ring
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hcoef
  have hscale' : Int.ModEq (q*243) (-1+q*(-332)) (d*(b+q*t)) := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-w, ?_⟩
    change d*(b+q*t) - (-1+q*(-332)) = q*243*(-w)
    change -332 - (a+d*t) = 243*w at hw
    linear_combination hbe - q*hw
  have hgcd : Int.gcd (q*243) d = 1 := by
    have hf : q*243 = (3:ℤ)^(j+6) := q_eq_mul j
    rw [hf]
    change ((3:ℤ)^(j+6)).natAbs.gcd ((2:ℤ)^k).natAbs = 1
    simp only [Int.natAbs_pow, Int.natAbs_ofNat]
    exact ((Nat.coprime_pow_left_iff (by omega : 0 < j+6) 3 (2^k)).2
      ((Nat.coprime_pow_right_iff hk 3 2).2 (by decide))).gcd_eq_one
  have hmod := Int.ModEq.cancel_left_div_gcd
    (show 0 < q*243 by positivity) (hscale.trans hscale')
  rw [hgcd, Int.ofNat_one, Int.ediv_one] at hmod
  change Int.ModEq ((3:ℤ)^(j+1)*243) ((2:ℤ)^n) (b+(3:ℤ)^(j+1)*t) at hmod
  rw [q_eq_mul] at hmod
  exact quote_digit n j t l b ⟨hb0,hblt⟩ hl hmod hd

private theorem minusThree_div (j : ℕ) (h : Even j) :
    (8:ℤ) ∣ 3*(3:ℤ)^(j+1)-1 := by
  obtain ⟨s,hs⟩ := h
  have hj : j+1 = 2*s+1 := by omega
  have hpow : Int.ModEq 8 ((3:ℤ)^2) 1 := by decide
  have hq : Int.ModEq 8 ((3:ℤ)^(j+1)) 3 := by
    rw [hj, pow_add, pow_mul]
    simpa only [one_pow, pow_one, one_mul] using (hpow.pow s).mul_right 3
  have h1 : Int.ModEq 8 (3*(3:ℤ)^(j+1)) 1 := (hq.mul_left 3).trans (by decide)
  exact Int.modEq_iff_dvd.mp h1.symm

private theorem minusThree_div_odd (j : ℕ) (h : Odd j) :
    (8:ℤ) ∣ (3:ℤ)^(j+1)-1 := by
  obtain ⟨s,hs⟩ := h
  have hj : j+1 = 2*(s+1) := by omega
  have hpow : Int.ModEq 8 ((3:ℤ)^2) 1 := by decide
  have h1 : Int.ModEq 8 ((3:ℤ)^(j+1)) 1 := by
    rw [hj, pow_mul]
    simpa only [one_pow] using hpow.pow (s+1)
  exact Int.modEq_iff_dvd.mp h1.symm

theorem five_offset_hits (n j c : ℕ) (h : ℤ) (hj : 76 ≤ j)
    (hc : c = 1 ∨ c = 2) (hh : fiveOffsets h) (he : Even n)
    (hn : (n : ℤ) = (c : ℤ)*3^j+h) : hasTwoThrough n (j+5) := by
  have h3 : Int.ModEq 2 ((3:ℤ)^j) 1 := by
    simpa using (show Int.ModEq 2 3 1 by decide).pow j
  have hp : Int.ModEq 2 (n:ℤ) ((c:ℤ)+h) := by
    rw [hn]
    simpa only [mul_one] using (h3.mul_left (c:ℤ)).add_right h
  have hnmod : (n:ℤ)%2 = 0 := by exact_mod_cast (Nat.even_iff.mp he)
  have hhmod : ((c:ℤ)+h)%2 = 0 := hp.symm.eq.trans hnmod
  unfold fiveOffsets at hh
  rcases hc with rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hhmod
  · have hn' : n+3=3^j := by
      exact_mod_cast (show (n:ℤ)+3=(3:ℤ)^j by rw [hn]; ring)
    obtain hje | hjo := Nat.even_or_odd j
    · exact negative_offset n j 3 110 0 3 hj hn' (by decide) (by decide)
        (minusThree_div j hje) (by decide) (by decide) (by decide)
    · exact negative_offset n j 3 171 4 1 hj hn' (by decide) (by decide)
        (by simpa using minusThree_div_odd j hjo) (by decide) (by decide) (by decide)
  · have hn' : n+1=3^j := by
      exact_mod_cast (show (n:ℤ)+1=(3:ℤ)^j by rw [hn]; ring)
    have hm : Int.ModEq 2 ((3:ℤ)^(j+1)) 1 := by
      simpa using (show Int.ModEq 2 3 1 by decide).pow (j+1)
    exact negative_offset n j 1 198 4 1 hj hn' (by decide) (by decide)
      (by simpa using Int.modEq_iff_dvd.mp hm.symm) (by decide) (by decide) (by decide)
  · exact positive_offset n j 0 1 hj (by exact_mod_cast hn) (by decide) (by decide) (by decide)
  · exact positive_offset n j 2 3 hj (by exact_mod_cast hn) (by decide) (by decide) (by decide)
  · exact positive_offset n j 8 2 hj (by exact_mod_cast hn) (by decide) (by decide) (by decide)

#print axioms five_offset_hits

end Erdos406
