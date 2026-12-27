module

public import Diameter.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Isolating an algebraic number from rational bounds

The input is a nonzero rational polynomial and a sequence of rational
brackets. At every index we retain just the distinct real roots in the
bracket. Stop at the first singleton. This definition never looks up a
target number. The theorem shows termination and correctness whenever the
brackets enclose one root and have arbitrarily small width.
-/

@[expose] public section
noncomputable section

namespace Erdos1045.Selector

open Polynomial Finset Classical

def candidates (p : Polynomial ℚ) (a b : ℚ) : Finset ℝ :=
  (p.aroots ℝ).toFinset.filter fun y => (a : ℝ) ≤ y ∧ y ≤ (b : ℝ)

theorem mem_candidates {p : Polynomial ℚ} {a b : ℚ} {y : ℝ} :
    y ∈ candidates p a b ↔ (p ≠ 0 ∧ aeval y p = 0) ∧ (a : ℝ) ≤ y ∧ y ≤ (b : ℝ) := by
  rw [candidates, mem_filter, Multiset.mem_toFinset, mem_aroots]

/-- A positive distance separating a specified point from all other entries. -/
theorem isolated (x : ℝ) (s : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ s, |x-y| < δ → y = x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨δ, hd, hs⟩ := ih
    by_cases h : a = x
    · exact ⟨δ, hd, fun y hy he => (mem_insert.mp hy).elim
        (fun e => e.trans h) (fun hm => hs y hm he)⟩
    · refine ⟨min δ |x-a|, lt_min hd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))), ?_⟩
      intro y hy he
      rcases mem_insert.mp hy with rfl | hmem
      · exact ((not_lt_of_ge (min_le_right _ _)) he).elim
      · exact hs _ hmem (he.trans_le (min_le_left _ _))

def found (p : Polynomial ℚ) (a b : ℕ → ℚ) (k : ℕ) :=
  (candidates p (a k) (b k)).card = 1

def index (p : Polynomial ℚ) (a b : ℕ → ℚ) : ℕ :=
  if h : ∃ k, found p a b k then Nat.find h else 0

def value (p : Polynomial ℚ) (a b : ℕ → ℚ) : ℝ :=
  ∑ y ∈ candidates p (a (index p a b)) (b (index p a b)), y

variable {p : Polynomial ℚ} {a b : ℕ → ℚ} {x : ℝ}

theorem terminate (hp : p ≠ 0) (hx : aeval x p = 0)
    (enclose : ∀ k, (a k : ℝ) ≤ x ∧ x ≤ (b k : ℝ))
    (shrink : ∀ δ : ℝ, 0 < δ → ∃ k, (b k : ℝ) - (a k : ℝ) < δ) :
    ∃ k, found p a b k := by
  obtain ⟨δ, hd, hs⟩ := isolated x (p.aroots ℝ).toFinset
  obtain ⟨k, hk⟩ := shrink δ hd
  refine ⟨k, Finset.card_eq_one.mpr ⟨x, ?_⟩⟩
  ext y
  rw [Finset.mem_singleton]
  constructor
  · intro hy
    refine hs y (mem_filter.mp hy).1 ?_
    obtain ⟨_,hl,hu⟩ := mem_candidates.mp hy
    obtain ⟨h₁,h₂⟩ := enclose k
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rintro rfl
    exact mem_candidates.mpr ⟨⟨hp,hx⟩,enclose k⟩

theorem certificate (hp : p ≠ 0) (hx : aeval x p = 0)
    (enclose : ∀ k, (a k : ℝ) ≤ x ∧ x ≤ (b k : ℝ))
    (shrink : ∀ δ : ℝ, 0 < δ → ∃ k, (b k : ℝ) - (a k : ℝ) < δ) :
    candidates p (a (index p a b)) (b (index p a b)) = {x} ∧
    ∀ k < index p a b, ¬found p a b k := by
  have h := terminate hp hx enclose shrink
  rw [index, dite_eq_left h]
  refine ⟨?_, fun k hk => Nat.find_min h hk⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (Nat.find_spec h)
  have hx' : x ∈ candidates p (a (Nat.find h)) (b (Nat.find h)) :=
    mem_candidates.mpr ⟨⟨hp,hx⟩,enclose _⟩
  rw [hy, Finset.mem_singleton] at hx'
  rw [hy, hx']

theorem exact_value (hp : p ≠ 0) (hx : aeval x p = 0)
    (enclose : ∀ k, (a k : ℝ) ≤ x ∧ x ≤ (b k : ℝ))
    (shrink : ∀ δ : ℝ, 0 < δ → ∃ k, (b k : ℝ) - (a k : ℝ) < δ) :
    x = value p a b := by
  rw [value, (certificate hp hx enclose shrink).1, Finset.sum_singleton]

end Erdos1045.Selector
