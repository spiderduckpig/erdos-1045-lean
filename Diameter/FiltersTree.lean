module

public import Diameter.FiltersPrices
public import Diameter.FiltersBoundary
import Diameter.BuildGroup0060

@[expose] public section

namespace Erdos1045.Filters.Local

open Grid

/-- Signs on the independent slots. -/
def sgn (x j : ℕ) : ℤ := if x.testBit j then -1 else 1

def coupling (p : List Price) (j i : ℕ) : ℤ :=
  if j = i then 0 else Grid.integer (lookup p (j - i + (i - j)))

def projection (m : ℕ) (t : Tables) (x : ℕ) : ℤ :=
  total (fun i => t.c (3*i % (2*m)) * sgn x i) m

def potential (m : ℕ) (p : List Price) (x j : ℕ) : ℤ :=
  sgn x j * total (fun i => coupling p j i * sgn x i) m

/-- A necessary condition for resistance to every single flip. -/
def Stable (m : ℕ) (p : List Price) (x : ℕ) : Prop :=
  ∀ j < m, -(m : ℤ) ≤ potential m p x j

theorem total_int (f : ℕ → ℤ) (m : ℕ) : total f m = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, ih, Finset.sum_range_succ]

/-- A cylinder of assignments. x fixes the negative bits on support a. -/
def Agrees (a x y : ℕ) : Prop :=
  ∀ i, a.testBit i = true → y.testBit i = x.testBit i

theorem Agrees.sign {a x y i : ℕ} (h : Agrees a x y) (hi : a.testBit i = true) :
    sgn y i = sgn x i := by
  simp [sgn, h i hi]

theorem Agrees.split {a x y j : ℕ} (h : Agrees a x y) (hx : x.testBit j = false) :
    Agrees (a ||| 2^j) x y ∨ Agrees (a ||| 2^j) (x ||| 2^j) y := by
  cases hj : y.testBit j with
  | false =>
    left
    intro i hi
    by_cases hij : i = j
    · subst i
      exact hj.trans hx.symm
    · rw [Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm hij), Bool.or_false] at hi
      exact h _ hi
  | true =>
    right
    intro i hi
    rw [Nat.testBit_lor]
    by_cases hij : i = j
    · simp [hij, hj]
    · rw [Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm hij), Bool.or_false] at hi
      rw [Nat.testBit_two_pow_of_ne (Ne.symm hij), Bool.or_false, h _ hi]

theorem Agrees.full {m x y : ℕ} (h : Agrees (2^m-1) x y)
    (hx : x < 2^m) (hy : y < 2^m) : y = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact h i (by simp [Nat.testBit_two_pow_sub_one, hi])
  · rw [bit_above hx (le_of_not_gt hi), bit_above hy (le_of_not_gt hi)]

def upper (a x i : ℕ) (v : ℤ) : ℤ := if a.testBit i then v * sgn x i else |v|

theorem Agrees.le_upper {a x y : ℕ} (h : Agrees a x y) (i : ℕ) (v : ℤ) :
    v * sgn y i ≤ upper a x i v := by
  unfold upper
  split
  next hi => rw [h.sign hi]
  next =>
    unfold sgn
    split
    · simpa using neg_le_abs v
    · simpa using le_abs_self v

/-- At a fixed coordinate j take a nonnegative combination of its stability
inequality and the projection bound. q=0 uses just the stability inequality. -/
def factor (q : ℕ) : ℤ := if q = 0 then 1 else (Grid.unit : ℤ)

def row (m : ℕ) (t : Tables) (p : List Price) (x j q i : ℕ) : ℤ :=
  let u := sgn x j * coupling p j i
  if q = 0 then u else (Grid.unit : ℤ) * u + q * t.c (3*i % (2*m))

theorem row_eq (m : ℕ) (t : Tables) (p : List Price) (x j q i : ℕ) :
    row m t p x j q i =
    factor q * (sgn x j * coupling p j i) + (q : ℤ) * t.c (3*i % (2*m)) := by
  by_cases h : q = 0 <;> simp [row, factor, h]

def reject (m : ℕ) (t : Tables) (p : List Price) (target a x j q : ℕ) : Bool :=
  decide (j < m) && a.testBit j &&
    decide (total (fun i => upper a x i (row m t p x j q i)) m + factor q * m <
      (q : ℤ) * target)

theorem reject_sound {m : ℕ} {t : Tables} {p : List Price} {target a x j q y : ℕ}
    (h : reject m t p target a x j q = true) (ha : Agrees a x y)
    (hs : Stable m p y) (hp : (target : ℤ) ≤ projection m t y) : False := by
  rw [reject, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hj, haj⟩, hbad⟩ := h
  have hc : factor q * potential m p y j + q * projection m t y ≤
      total (fun i => upper a x i (row m t p x j q i)) m := by
    simp only [potential, projection, total_int, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hh := ha.le_upper i (row m t p x j q i)
    apply le_trans (le_of_eq ?_) hh
    rw [ha.sign haj, row_eq]
    ring
  have hf : 0 ≤ factor q := by
    unfold factor
    split <;> positivity
  have h₁ := mul_le_mul_of_nonneg_left (hs j hj) hf
  have h₂ := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg q)
  linarith

inductive Tree where
  | leaf
  | cut (j q : ℕ)
  | branch (j : ℕ) (pos neg : Tree)

/-- Every branch covers both assignments to a new bit. A cut is valid
only for a fixed bit. A leaf must specify a full balanced word. -/
def check (m : ℕ) (t : Tables) (p : List Price) (target : ℕ) : Tree → ℕ → ℕ → Bool
  | .leaf, a, x =>
    decide (a = 2^m - 1) && decide (x < 2^m) &&
      rotateCheck m [balancedCode m] (2*m) x
  | .cut j q, a, x => reject m t p target a x j q
  | .branch j pos neg, a, x =>
    !x.testBit j && check m t p target pos (a ||| 2^j) x &&
      check m t p target neg (a ||| 2^j) (x ||| 2^j)

theorem rotateCheck_balanced {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {x k : ℕ} (hx : x < 2^m)
    (h : rotateCheck m [balancedCode m] k x = true) : Word.Balanced (word m x) := by
  induction k generalizing x with
  | zero => simp [rotateCheck] at h
  | succ k ih =>
    rw [rotateCheck, Bool.or_eq_true] at h
    rcases h with h | h
    · have he : x = balancedCode m := by simpa using List.contains_iff_mem.mp h
      rw [he, word_balancedCode]
      exact Word.balanced_canonical hm
    · obtain ⟨u, hu⟩ := (ih (bound_turn (by omega) hx) h).to_canonical
      refine (Word.Balanced.iff_canonical hm).mpr ⟨u + 1, fun i => ?_⟩
      rw [word_turn hx] at hu
      rw [← add_assoc]
      exact hu i

theorem check_sound {m : ℕ} [NeZero m] {t : Tables} {p : List Price}
    {target a x y : ℕ} {tree : Tree}
    (hm : 3 ≤ m) (hy : y < 2^m) (ha : Agrees a x y)
    (h : check m t p target tree a x = true)
    (hs : Stable m p y) (hp : (target : ℤ) ≤ projection m t y) :
    Word.Balanced (word m y) := by
  induction tree generalizing a x with
  | leaf =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hx⟩, hg⟩ := h
    rw [ha.full hx hy]
    exact rotateCheck_balanced hm hx hg
  | cut j q => exact False.elim (reject_sound h ha hs hp)
  | branch j pos neg ihp ihn =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases ha.split h.1.1 with h' | h'
    · exact ihp h' h.1.2
    · exact ihn h' h.2

theorem tree_sound {m : ℕ} [NeZero m] {t : Tables} {p : List Price}
    {target y : ℕ} {tree : Tree}
    (hm : 3 ≤ m) (hy : y < 2^m)
    (h : check m t p target tree 0 0 = true)
    (hs : Stable m p y) (hp : (target : ℤ) ≤ projection m t y) :
    Word.Balanced (word m y) :=
  check_sound hm hy (by intro i hi; simp at hi) h hs hp

end Erdos1045.Filters.Local
