import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace Erdos406.Collision

def trit (X i : ℕ) := X / 3^i % 3
def Clean (X : ℕ) := ∀ i, trit X i < 2
def block (X i h : ℕ) := X / 3^i % 3^h
def gap (x y : ℕ) := (x-y)+(y-x)
def centered (x m : ℕ) := min (x%m) (m-x%m)

/-- Every low remainder of a clean word lies strictly below half the modulus. -/
theorem half {X : ℕ} (hc : Clean X) (k : ℕ) : 2*(X % 3^k) < 3^k := by
  induction k with
  | zero => simp only [pow_zero]; omega
  | succ k ih =>
    have top := hc k
    unfold trit at top
    have d := Nat.mul_le_mul_left (3^k) (show X/3^k%3 ≤ 1 by omega)
    rw [mul_one] at d
    rw [pow_succ,Nat.mod_mul]
    omega

private theorem scale {X i j h : ℕ} (hij : i ≤ j) :
    (X % 3^(i+h))*3^(j-i) =
    (X % 3^i)*3^(j-i) + 3^j * block X i h := by
  rw [pow_add,Nat.mod_mul,Nat.add_mul]
  unfold block
  rw [show 3^i * (X / 3^i % 3^h) * 3^(j-i) =
      (3^(j-i)*3^i)*(X/3^i%3^h) by ring, Nat.pow_sub_mul_pow _ hij]

private theorem separation {M r s a b : ℕ} (hr : 2*r < M) (hs : 2*s < M) :
    a = b ↔ 2*gap (r+M*a) (s+M*b) < M := by
  unfold gap
  constructor
  · intro e; subst b; omega
  · intro h
    have f (x y : ℕ) (lt : x < y) : M*x + M ≤ M*y := by
      have := Nat.mul_le_mul_left M (show x+1 ≤ y by omega)
      rw [Nat.mul_add,mul_one] at this
      exact this
    rcases Nat.lt_trichotomy a b with l|e|g
    · have := f a b l
      omega
    · exact e
    · have := f b a g
      omega

/-- Only the two lower remainders need to obey the half-modulus bounds. -/
theorem aligned_of_bounds {X i j : ℕ} (hij : i ≤ j)
    (hi : 2*(X%3^i) < 3^i) (hj : 2*(X%3^j) < 3^j) (h : ℕ) :
    block X i h = block X j h ↔
    2*gap ((X%3^(i+h))*3^(j-i)) (X%3^(j+h)) < 3^j := by
  have r := Nat.mul_lt_mul_of_pos_left hi (Nat.pow_pos (by decide : 0<3) : 0<3^(j-i))
  rw [Nat.pow_sub_mul_pow _ hij, show 3^(j-i)*(2*(X%3^i)) =
      2*((X%3^i)*3^(j-i)) by ring] at r
  have s : X%3^(j+h) = X%3^j + 3^j*block X j h := by rw [pow_add,Nat.mod_mul]; rfl
  rw [scale hij,s]
  exact separation r hj

theorem aligned_iff {X i j : ℕ} (hc : Clean X) (hij : i ≤ j) (h : ℕ) :
    block X i h = block X j h ↔
    2*gap ((X%3^(i+h))*3^(j-i)) (X%3^(j+h)) < 3^j :=
  aligned_of_bounds hij (half hc i) (half hc j) h

/-- In a common half interval, ordinary distance agrees with circular distance. -/
private theorem short_rep {a b d m : ℕ} (ha : 2*a < m) (hb : 2*b < m)
    (he : a ≡ d+b [MOD m]) : gap a b = centered d m := by
  have e : a+m-b ≡ d [MOD m] := by
    apply Nat.ModEq.add_right_cancel' b
    rw [Nat.sub_add_cancel (by omega)]
    unfold Nat.ModEq
    rw [Nat.add_mod_right]
    exact he
  unfold Nat.ModEq at e
  unfold centered gap
  rw [← e]
  rcases Nat.le_total b a with l|g
  · rw [show a+m-b = (a-b)+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases eq : a=b
    · subst b
      rw [show a+m-a=m by omega,Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega

theorem modular_gap {X i j : ℕ} (hc : Clean X) (hij : i ≤ j) (h : ℕ) :
    gap ((X%3^(i+h))*3^(j-i)) (X%3^(j+h)) =
      centered ((3^(j-i)-1)*X) (3^(j+h)) := by
  have p : 0 < 3^(j-i) := Nat.pow_pos (by decide)
  have f : 3^(i+h)*3^(j-i) = 3^(j+h) := by
    rw [← pow_add,show i+h+(j-i)=j+h by omega]
  have r := Nat.mul_lt_mul_of_pos_right (half hc (i+h)) p
  rw [f,Nat.mul_assoc] at r
  apply short_rep r (half hc (j+h))
  have a : X%3^(i+h) ≡ X [MOD 3^(i+h)] := Nat.mod_mod _ _
  have g := a.mul_right' (3^(j-i))
  rw [f] at g
  have b : X ≡ X%3^(j+h) [MOD 3^(j+h)] := (Nat.mod_mod _ _).symm
  have e : X*3^(j-i) = (3^(j-i)-1)*X + X := by
    rw [← Nat.succ_mul, show Nat.succ ((3:ℕ)^(j-i)-1) = 3^(j-i) by omega,Nat.mul_comm]
  rw [e] at g
  exact g.trans (b.add_left _)

/-- Exact modular test for the occurrence of identical h-trit blocks. -/
theorem modular_iff {X i j : ℕ} (hc : Clean X) (hij : i ≤ j) (h : ℕ) :
    block X i h = block X j h ↔
    2*centered ((3^(j-i)-1)*X) (3^(j+h)) < 3^j := by
  rw [aligned_iff hc hij,modular_gap hc hij]

theorem power_iff {n i j : ℕ} (hc : Clean (2^n)) (hij : i < j) (h : ℕ) :
    block (2^n) i h = block (2^n) j h ↔
    2*centered ((3^(j-i)-1)*2^n) (3^(j+h)) < 3^j :=
  modular_iff hc hij.le h

private theorem blocks_of_trits {X i j h : ℕ}
    (ht : ∀ k < h, trit X (i+k) = trit X (j+k)) : block X i h = block X j h := by
  induction h with
  | zero => unfold block; simp only [pow_zero]; omega
  | succ h ih =>
    have prev := ih (fun k hk => ht k (by omega))
    have top := ht h (by omega)
    rw [trit,trit,pow_add,pow_add _ j,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at top
    unfold block at prev ⊢
    rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=X/3^j),prev,top]

open Finset

/-- Count each pair once, excluding the diagonal, by the centered modular test. -/
def pairs (X h : ℕ) (s : Finset ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter fun p => p.1 < p.2 ∧
    2*centered ((3^(p.2-p.1)-1)*X) (3^(p.2+h)) < 3^p.2

private def ordered {α : Type} [DecidableEq α] (f : ℕ → α) (s : Finset ℕ) :=
  (s ×ˢ s).filter fun p => f p.1 = f p.2

private def strict {α : Type} [DecidableEq α] (f : ℕ → α) (s : Finset ℕ) :=
  (s ×ˢ s).filter fun p => p.1 < p.2 ∧ f p.1 = f p.2

private theorem counting {α : Type} [DecidableEq α] (f : ℕ → α) (s : Finset ℕ) :
    (ordered f s).card = s.card + 2*(strict f s).card := by
  let rev := (s ×ˢ s).filter fun p => p.2 < p.1 ∧ f p.1 = f p.2
  have swap : (strict f s).card = rev.card := by
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨i,j⟩ h
      simp only [strict,mem_filter,mem_product] at h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h.1.2,h.1.1⟩,h.2.1,h.2.2.symm⟩
    · rintro ⟨i,j⟩ h
      simp only [rev,mem_filter,mem_product] at h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h.1.2,h.1.1⟩,h.2.1,h.2.2.symm⟩
    · intro p _; rfl
    · intro p _; rfl
  have part : ordered f s = s.diag ∪ (strict f s ∪ rev) := by
    ext ⟨i,j⟩
    simp only [ordered,strict,rev,mem_filter,mem_product,mem_union,mem_diag]
    constructor
    · rintro ⟨⟨a,b⟩,e⟩
      rcases Nat.lt_trichotomy i j with l|m|g
      · exact Or.inr (Or.inl ⟨⟨a,b⟩,l,e⟩)
      · exact Or.inl ⟨a,m⟩
      · exact Or.inr (Or.inr ⟨⟨a,b⟩,g,e⟩)
    · rintro (⟨a,rfl⟩|⟨t,_,e⟩|⟨t,_,e⟩)
      · exact ⟨⟨a,a⟩,rfl⟩
      · exact ⟨t,e⟩
      · exact ⟨t,e⟩
  have d : Disjoint s.diag (strict f s ∪ rev) := by
    rw [disjoint_left]
    intro p hp h
    have e := (mem_diag.mp hp).2
    rcases mem_union.mp h with l|g
    · exact (mem_filter.mp l).2.1.ne e
    · exact (mem_filter.mp g).2.1.ne e.symm
  have e : Disjoint (strict f s) rev := by
    rw [disjoint_left]
    intro p l g
    exact (mem_filter.mp l).2.1.asymm (mem_filter.mp g).2.1
  rw [part,card_union_of_disjoint d,card_union_of_disjoint e,diag_card,← swap,two_mul]

private theorem squares {α : Type} [DecidableEq α] [Fintype α] (f : ℕ → α) (s : Finset ℕ) :
    (ordered f s).card = ∑ a : α, (s.filter fun i => f i = a).card ^ 2 := by
  have maps : Set.MapsTo (fun p : ℕ × ℕ => f p.1) (↑(ordered f s) : Set (ℕ × ℕ))
      (↑(univ : Finset α) : Set α) := by intro p _; exact mem_univ _
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro a _
  let t := s.filter fun i => f i = a
  have e : (ordered f s).filter (fun p => f p.1 = a) = t ×ˢ t := by
    ext ⟨i,j⟩
    simp only [ordered,t,mem_filter,mem_product]
    exact ⟨fun ⟨⟨⟨u,v⟩,g⟩,h⟩ => ⟨⟨u,h⟩,v,g.symm.trans h⟩,
      fun ⟨⟨u,g⟩,v,h⟩ => ⟨⟨⟨u,v⟩,g.trans h.symm⟩,g⟩⟩
  rw [e,card_product,pow_two]

private theorem convex (x q : ℕ) : (2*q+1)*x ≤ x^2 + q*(q+1) := by
  rcases le_or_gt x q with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ ≤ (2*(x+k)+1)*x + k*(k+1) := Nat.le_add_right _ _
      _ = _ := by ring
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ x by omega)
    calc
      _ ≤ (2*q+1)*(q+1+k) + k*(k+1) := Nat.le_add_right _ _
      _ = _ := by ring

private theorem concentrations {α : Type} [DecidableEq α] [Fintype α] (f : ℕ → α)
    (s : Finset ℕ) (q : ℕ) :
    (2*q+1)*s.card ≤ (s.card+2*(strict f s).card) + Fintype.card α * (q*(q+1)) := by
  have maps : Set.MapsTo f (↑s : Set ℕ) (↑(univ : Finset α) : Set α) :=
    fun _ _ => mem_univ _
  have g := sum_le_sum (s:=univ) (fun (a : α) _ => convex (s.filter fun i => f i = a).card q)
  rw [← mul_sum,← card_eq_sum_card_fiberwise maps,sum_add_distrib,← squares,
    counting,sum_const,card_univ] at g
  exact g

/-- The h trits of a block, encoded as a binary word because X is clean. -/
def word {X : ℕ} (hc : Clean X) (h i : ℕ) : Fin h → Fin 2 :=
  fun k => ⟨trit X (i+k.val),hc _⟩

theorem word_iff {X : ℕ} (hc : Clean X) (i j h : ℕ) :
    word hc h i = word hc h j ↔ block X i h = block X j h := by
  constructor
  · intro e
    apply blocks_of_trits
    intro k hk
    exact congrArg (fun f : Fin h → Fin 2 => (f ⟨k,hk⟩).val) e
  · intro e
    have eq : X/3^i ≡ X/3^j [MOD 3^h] := e
    funext k
    apply Fin.ext
    have g := eq.of_dvd (pow_dvd_pow 3 (show k.val+1 ≤ h from k.isLt))
    rw [pow_succ] at g
    change trit X (i+k.val) = trit X (j+k.val)
    rw [trit,trit,pow_add,pow_add _ j,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (X/3^j),g]

private theorem strict_eq {X : ℕ} (hc : Clean X) (s : Finset ℕ) (h : ℕ) :
    strict (word hc h) s = pairs X h s := by
  ext ⟨i,j⟩
  simp only [strict,pairs,mem_filter,mem_product,word_iff]
  by_cases e : i < j
  · rw [modular_iff hc e.le]
  · simp [e]

/-- Diagonal and two orientations of each distinct pair give the second moment. -/
theorem moment {X : ℕ} (hc : Clean X) (s : Finset ℕ) (h : ℕ) :
    s.card+2*(pairs X h s).card =
      ∑ w : Fin h → Fin 2, (s.filter fun i => word hc h i = w).card^2 := by
  rw [← squares, counting, strict_eq]

theorem tangent {X : ℕ} (hc : Clean X) (s : Finset ℕ) (h q : ℕ) :
    (2*q+1)*s.card ≤ s.card+2*(pairs X h s).card+2^h*(q*(q+1)) := by
  have p := concentrations (word hc h) s q
  rw [strict_eq,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at p
  exact p

private theorem minimum {m n q r c : ℕ} (e : n = m*q+r)
    (p : (2*q+1)*n ≤ n+2*c + m*(q*(q+1))) :
    m*q^2 + (2*q+1)*r ≤ n+2*c := by
  have d : m*q^2 + (2*q+1)*r + m*(q*(q+1)) = (2*q+1)*n := by rw [e]; ring
  omega

/-- Sharp integer lower bound for pairs among N positions distributed over 2^h words. -/
theorem integer_bound {X : ℕ} (hc : Clean X) (s : Finset ℕ) (h : ℕ) :
    let q := s.card / 2^h
    let r := s.card % 2^h
    2^h*q*(q-1) + 2*q*r ≤ 2*(pairs X h s).card := by
  let m := 2^h
  let q := s.card/m
  let r := s.card%m
  have e : s.card = m*q+r := (Nat.div_add_mod _ _).symm
  have p := minimum e (tangent hc s h q)
  have f (k : ℕ) : m*k + r + (m*k*(k-1)+2*k*r) = m*k^2 + (2*k+1)*r := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel]; ring
  have a := f q
  rw [← e] at a
  change m*q*(q-1) + 2*q*r ≤ 2*(pairs X h s).card
  exact Nat.le_of_add_le_add_left (a := s.card) (a.trans_le p)

/-- The Cauchy bound strengthened by the exact integer remainder term. -/
theorem remainder_bound {X : ℕ} (hc : Clean X) (s : Finset ℕ) (h : ℕ) :
    let r := s.card % 2^h
    s.card^2 + r*(2^h-r) ≤ 2^h*(s.card+2*(pairs X h s).card) := by
  let m := 2^h
  let q := s.card/m
  let r := s.card%m
  have e : s.card = m*q+r := (Nat.div_add_mod _ _).symm
  have p := minimum e (tangent hc s h q)
  have rle : r ≤ m := (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<2))).le
  change s.card^2 + r*(m-r) ≤ m*(s.card+2*(pairs X h s).card)
  calc
    _ = (m*q+r)^2 + r*(m-r) := by rw [← e]
    _ = m*(m*q^2 + (2*q+1)*r) := by
      have z := Nat.sub_add_cancel rle
      calc
        _ = m^2*q^2 + 2*m*q*r + r*(m-r+r) := by ring
        _ = _ := by rw [z]; ring
    _ ≤ _ := Nat.mul_le_mul_left m p

theorem cauchy {X : ℕ} (hc : Clean X) (s : Finset ℕ) (h : ℕ) :
    s.card^2 ≤ 2^h*(s.card+2*(pairs X h s).card) :=
  (Nat.le_add_right _ _).trans (remainder_bound hc s h)

theorem power_bound {n : ℕ} (hc : Clean (2^n)) (N h : ℕ) :
    N^2 ≤ 2^h*(N+2*(pairs (2^n) h (range N)).card) := by
  simpa only [card_range] using cauchy hc (range N) h

/-- A deficient modular pair count certifies the occurrence of a forbidden trit. -/
theorem detects_two {X : ℕ} (s : Finset ℕ) (h : ℕ)
    (p : 2^h*(s.card+2*(pairs X h s).card) < s.card^2) :
    ∃ i, trit X i = 2 := by
  by_contra hn
  have c : Clean X := by
    intro i
    have ne : trit X i ≠ 2 := fun e => hn ⟨i,e⟩
    have lt : trit X i < 3 := Nat.mod_lt _ (by decide)
    omega
  exact Nat.not_lt_of_ge (cauchy c s h) p

/-- The modular count depends only on the prefix of trits actually inspected. -/
theorem pairs_local {X h k : ℕ} (s : Finset ℕ) (hs : ∀ i ∈ s, i+h ≤ k) :
    pairs (X%3^k) h s = pairs X h s := by
  ext ⟨i,j⟩
  simp only [pairs,mem_filter,mem_product]
  by_cases hj : j ∈ s
  · have c : X%3^k ≡ X [MOD 3^k] := Nat.mod_mod _ _
    have e := (c.of_dvd (pow_dvd_pow 3 (hs j hj))).mul_left (3^(j-i)-1)
    unfold Nat.ModEq at e
    unfold centered
    rw [e]
  · simp [hj]

private theorem prefix_clean {X k : ℕ} (p : ∀ i < k, trit X i < 2) : Clean (X%3^k) := by
  intro i
  by_cases hi : i < k
  · have e := Nat.mod_mod_of_dvd X (pow_dvd_pow 3 (show i+1 ≤ k by omega))
    rw [pow_succ] at e
    rw [trit,← Nat.mod_mul_right_div_self,e,Nat.mod_mul_right_div_self]
    exact p i hi
  · have a := (Nat.mod_lt X (Nat.pow_pos (by decide : 0<3) : 0<3^k)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i))
    rw [trit,Nat.div_eq_of_lt a]
    decide

/-- A deficiency even against the sharp rounded bound locates a 2 below the chosen cut. -/
theorem local_two {X h k : ℕ} (s : Finset ℕ) (hs : ∀ i ∈ s, i+h ≤ k)
    (p : let r := s.card % 2^h
         2^h*(s.card+2*(pairs X h s).card) < s.card^2 + r*(2^h-r)) :
    ∃ i < k, trit X i = 2 := by
  by_contra hn
  have c : Clean (X%3^k) := by
    apply prefix_clean
    intro i hi
    have ne : trit X i ≠ 2 := fun e => hn ⟨i,hi,e⟩
    have lt : trit X i < 3 := Nat.mod_lt _ (by decide)
    omega
  have b := remainder_bound c s h
  rw [pairs_local s hs] at b
  exact Nat.not_lt_of_ge b p

private def ones (n : ℕ) := (3^n-1)/2

private theorem ones_eq (n : ℕ) : 2*ones n + 1 = 3^n := by
  have h : (3:ℕ)^n % 2 = 1 := by rw [Nat.pow_mod]; simp
  have p : 0 < (3:ℕ)^n := Nat.pow_pos (by decide)
  unfold ones
  omega

private theorem ones_trit (n i : ℕ) : trit (ones n) i = if i < n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [trit,ones]
  | succ n ih =>
    have e := ones_eq (n+1)
    have d := ones_eq n
    rw [pow_succ] at e
    cases i with
    | zero =>
      rw [trit,pow_zero,Nat.div_one,if_pos (by omega)]
      omega
    | succ i =>
      have sh : trit (ones (n+1)) (i+1) = trit (ones (n+1)/3) i := by
        rw [trit,trit,Nat.div_div_eq_div_mul,pow_succ']
      rw [sh,show ones (n+1) / 3 = ones n by omega,ih]
      simp

private theorem ones_clean (n : ℕ) : Clean (ones n) := by
  intro i
  rw [ones_trit]
  split <;> decide

/-- For every positive separation, both neighboring distances at the cut occur. -/
theorem sharp {j : ℕ} (hj : 0<j) :
    ∃ X Y, Clean X ∧ Clean Y ∧ block X 0 1 = block X j 1 ∧ block Y 0 1 ≠ block Y j 1 ∧
    2*centered ((3^j-1)*X) (3^(j+1)) + 1 = 3^j ∧
    2*centered ((3^j-1)*Y) (3^(j+1)) = 3^j+1 := by
  have a := ones_clean (j+1)
  have b := ones_clean j
  have d := ones_eq j
  have e := ones_eq (j+1)
  rw [pow_succ] at e
  have lo : ones j % 3 = 1 := by simpa [trit] using (ones_trit j 0).trans (if_pos hj)
  have hi : ones (j+1) % 3 = 1 := by
    simpa [trit] using (ones_trit (j+1) 0).trans (if_pos (by omega))
  refine ⟨ones (j+1),ones j,a,b,?_,?_,?_,?_⟩
  · change trit (ones (j+1)) 0 = trit (ones (j+1)) j
    rw [ones_trit,ones_trit,if_pos (by omega),if_pos (by omega)]
  · change trit (ones j) 0 ≠ trit (ones j) j
    rw [ones_trit,ones_trit,if_pos hj,if_neg (by omega)]
    decide
  · have m := modular_gap a (Nat.zero_le j) 1
    rw [Nat.sub_zero,zero_add,pow_one,hi,one_mul,pow_succ,
      Nat.mod_eq_of_lt (by omega : ones (j+1) < 3^j*3)] at m
    rw [pow_succ,← m]
    unfold gap
    omega
  · have m := modular_gap b (Nat.zero_le j) 1
    rw [Nat.sub_zero,zero_add,pow_one,lo,one_mul,pow_succ,
      Nat.mod_eq_of_lt (by omega : ones j < 3^j*3)] at m
    rw [pow_succ,← m]
    unfold gap
    omega
#print axioms half
#print axioms aligned_of_bounds
#print axioms aligned_iff
#print axioms modular_gap
#print axioms modular_iff
#print axioms power_iff
#print axioms word_iff
#print axioms moment
#print axioms tangent
#print axioms integer_bound
#print axioms remainder_bound
#print axioms cauchy
#print axioms power_bound
#print axioms detects_two
#print axioms pairs_local
#print axioms local_two
#print axioms sharp

end Erdos406.Collision
