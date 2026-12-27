module

public import Diameter.FiltersBits
import Diameter.BuildAfterConvexGreenBound

@[expose] public section

namespace Erdos1045.Filters

/-- The cost of one unordered pair is nonnegative. The Boolean states
whether disagreement (true) or agreement (false) is charged. -/
structure Price where
  diff : Bool
  amount : ℕ

structure Fee where
  i : ℕ
  j : ℕ
  price : Price

def Fee.applies (f : Fee) (x : ℕ) : Bool :=
  if f.price.diff then x.testBit f.i ^^ x.testBit f.j
  else !(x.testBit f.i ^^ x.testBit f.j)

def Fee.cost (f : Fee) (x : ℕ) : ℕ :=
  (f.applies x).toNat * f.price.amount

def Fee.bits (f : Fee) (m : ℕ) : ℕ :=
  let z := columns m f.i ^^^ columns m f.j
  if f.price.diff then z else allMask m ^^^ z

theorem Fee.bits_eq (f : Fee) {m x : ℕ} (hx : x < 2 ^ m) :
    (f.bits m).testBit x = f.applies x := by
  cases h : f.price.diff <;> simp [bits, applies, h, allMask_bit, columns, plane_bit, hx]

/-- Pair prices at distances 1,2,...,m−1 are stored at indices 0,1,...,m−2. -/
def fees (m : ℕ) (p : List Price) : List Fee :=
  (List.range m).flatMap fun j => (List.range j).map fun i =>
    ⟨i, j, p.getD (j - i - 1) ⟨false, 0⟩⟩

def cost (fs : List Fee) (x : ℕ) := (fs.map (fun f => f.cost x)).sum

/-- A list of planes encodes a nonnegative integer in every column. -/
def value (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: s => (a.testBit x).toNat + 2 * value x s

def carry (a b c : ℕ) : ℕ := (a &&& b) ||| ((a ^^^ b) &&& c)

theorem carry_eq (a b c x : ℕ) :
    ((a ^^^ b ^^^ c).testBit x).toNat + 2 * ((carry a b c).testBit x).toNat =
    (a.testBit x).toNat + (b.testBit x).toNat + (c.testBit x).toNat := by
  simp only [carry, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor]
  cases a.testBit x <;> cases b.testBit x <;> cases c.testBit x <;> rfl

/-- Add w in the columns selected by t, with incoming carry c.
A final carry can be discarded for a one-sided exclusion. -/
def addCost (t : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | w, c, a :: s =>
    let b := if w % 2 = 1 then t else 0
    (a ^^^ b ^^^ c) :: addCost t (w / 2) (carry a b c) s

theorem addCost_le (x t w c : ℕ) (s : List ℕ) :
    value x (addCost t w c s) ≤
    value x s + (t.testBit x).toNat * w + (c.testBit x).toNat := by
  induction s generalizing w c with
  | nil => simp [addCost, value]
  | cons a s ih =>
    let b := if w % 2 = 1 then t else 0
    have h := ih (w / 2) (carry a b c)
    have e := carry_eq a b c x
    have hw : (b.testBit x).toNat + 2 * ((t.testBit x).toNat * (w / 2)) =
        (t.testBit x).toNat * w := by
      unfold b
      split <;> cases t.testBit x <;> simp <;> omega
    change ((a ^^^ b ^^^ c).testBit x).toNat +
        2 * value x (addCost t (w / 2) (carry a b c) s) ≤
        (a.testBit x).toNat + 2 * value x s + (t.testBit x).toNat * w +
        (c.testBit x).toNat
    omega

def accumulate (m : ℕ) (fs : List Fee) (s : List ℕ) : List ℕ :=
  fs.foldr (fun f a => addCost (f.bits m) f.price.amount 0 a) s

theorem accumulate_le {m x : ℕ} (hx : x < 2 ^ m) (fs : List Fee) (s : List ℕ) :
    value x (accumulate m fs s) ≤ cost fs x + value x s := by
  induction fs with
  | nil => simp [accumulate, cost]
  | cons f fs ih =>
    have h := addCost_le x (f.bits m) f.price.amount 0 (accumulate m fs s)
    rw [f.bits_eq hx, Nat.zero_testBit, Bool.toNat_false, add_zero] at h
    have eq : cost (f :: fs) x = f.cost x + cost fs x := by simp [cost]
    rw [eq, Fee.cost]
    change value x (addCost (f.bits m) f.price.amount 0 (accumulate m fs s)) ≤ _
    omega

theorem high_of_bit {x k : ℕ} {s : List ℕ}
    (h : (s.getD k 0).testBit x = true) : 2 ^ k ≤ value x s := by
  induction s generalizing k with
  | nil => simp [List.getD] at h
  | cons a s ih =>
    cases k with
    | zero =>
      have ha : a.testBit x = true := by simpa [List.getD] using h
      simp [value, ha]
    | succ k =>
      have h' : (s.getD k 0).testBit x = true := by simpa [List.getD] using h
      have := ih h'
      rw [value, pow_succ]
      omega

theorem zero_value (x k : ℕ) : value x (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, value, ih]

/-- Start each column at 2^k − 1 − limit. A set bit k after adding all
charges certifies that the limit is exceeded. -/
def expensive (m k limit : ℕ) (fs : List Fee) : ℕ :=
  let s := addCost (allMask m) (2 ^ k - 1 - limit) 0 (List.replicate (k + 1) 0)
  (accumulate m fs s).getD k 0

theorem expensive_sound {m k x limit : ℕ} {fs : List Fee}
    (hx : x < 2 ^ m) (hl : limit < 2 ^ k)
    (h : (expensive m k limit fs).testBit x = true) : limit < cost fs x := by
  let s := addCost (allMask m) (2 ^ k - 1 - limit) 0 (List.replicate (k + 1) 0)
  have h₀ := addCost_le x (allMask m) (2 ^ k - 1 - limit) 0 (List.replicate (k + 1) 0)
  rw [allMask_bit, decide_eq_true hx, Bool.toNat_true, Nat.zero_testBit,
    Bool.toNat_false, zero_value] at h₀
  have h₁ : 2 ^ k ≤ value x (accumulate m fs s) := high_of_bit h
  have h₂ := accumulate_le hx fs s
  change value x s ≤ _ at h₀
  omega

/-- Joint orbit and integer cost check. The predicate keep need only be
invariant under the generators. No invariance of the rounded prices is used. -/
theorem cover_of_cost {m k limit : ℕ} {rs : List ℕ} {fs : List Fee}
    (hm : 0 < m) (hl : limit < 2 ^ k)
    (check : (nonminimal m ||| support rs ||| expensive m k limit fs) = allMask m)
    {keep : ℕ → Prop} (hkeep : Invariant m keep)
    (bound : ∀ x < 2 ^ m, keep x → cost fs x ≤ limit)
    (x : ℕ) (hx : x < 2 ^ m) (hk : keep x) : Covered m rs x := by
  refine cover_of_descent ?_ x hx hk
  intro y hy hky
  have hb := congrArg (fun t : ℕ => t.testBit y) check
  change (nonminimal m ||| support rs ||| expensive m k limit fs).testBit y =
    (allMask m).testBit y at hb
  rw [Nat.testBit_lor, Nat.testBit_lor, allMask_bit, decide_eq_true hy, Bool.or_eq_true,
    Bool.or_eq_true] at hb
  rcases hb with (h | h) | h
  · obtain ⟨z, hz, h'⟩ := nonminimal_sound hm hy h
    exact .inr ⟨z, hz, h', (h'.invariant hm hy hkeep).symm ▸ hky⟩
  · exact .inl ⟨y, mem_of_support h, .refl⟩
  · exact False.elim ((not_le.mpr (expensive_sound hy hl h)) (bound y hy hky))

end Erdos1045.Filters
