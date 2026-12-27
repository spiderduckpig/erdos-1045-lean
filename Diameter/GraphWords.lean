module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Diameter.BuildAfterEvenTrialEnergy

/-!
# Positive block words up to rotation and reversal

A subset of the gaps between n successive slots specifies a composition.
We enumerate in increasing mask order. Internally the last block is at the
front, so the next slot either extends that block or starts a new block.
-/

@[expose] public section

namespace Erdos1045.Sine

def extendLast : List ℕ → Option (List ℕ)
  | [] => none
  | x :: xs => some ((x+1) :: xs)

def reversedCompositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 =>
      let l := reversedCompositions n
      l.filterMap extendLast ++ l.map (1 :: ·)

def compositions (n : ℕ) : List (List ℕ) := (reversedCompositions n).map List.reverse

def canonical (c : List ℕ) : Bool :=
  (decide (3 ≤ c.length) && decide (c.length % 2 = 1)) &&
    (List.range c.length).all fun i =>
      decide (c ≤ c.rotate i) && decide (c ≤ c.reverse.rotate i)

def words (n : ℕ) : List (List ℕ) := (compositions n).filter canonical

theorem mem_reversedCompositions {n : ℕ} {c : List ℕ} (hs : c.sum = n)
    (hp : ∀ x ∈ c, 0 < x) : c ∈ reversedCompositions n := by
  induction n generalizing c with
  | zero =>
    cases c with
    | nil => simp [reversedCompositions]
    | cons a l =>
      have := hp a (by simp)
      rw [List.sum_cons] at hs
      omega
  | succ n ih =>
    cases c with
    | nil => simp at hs
    | cons a l =>
      have ha := hp a (by simp)
      have hl : ∀ x ∈ l, 0 < x := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      rw [List.sum_cons] at hs
      rw [reversedCompositions,List.mem_append]
      by_cases h : a = 1
      · refine .inr (List.mem_map.mpr ⟨l,ih (by omega) hl,?_⟩)
        rw [h]
      refine .inl (List.mem_filterMap.mpr ⟨(a-1) :: l,ih ?_ ?_,?_⟩)
      · rw [List.sum_cons]
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        exact hl _ hx
      simp only [extendLast,Nat.sub_add_cancel ha]

theorem mem_compositions {n : ℕ} {c : List ℕ} (hs : c.sum = n)
    (hp : ∀ x ∈ c, 0 < x) : c ∈ compositions n := by
  refine List.mem_map.mpr ⟨c.reverse,mem_reversedCompositions ?_ ?_,List.reverse_reverse _⟩
  · rwa [List.sum_reverse]
  simpa using hp

theorem mem_words {n : ℕ} {c : List ℕ} (hm : c ∈ compositions n)
    (hl : 3 ≤ c.length) (ho : Odd c.length) (hr : ∀ i, c ≤ c.rotate i)
    (hf : ∀ i, c ≤ c.reverse.rotate i) : c ∈ words n := by
  refine List.mem_filter.mpr ⟨hm,?_⟩
  have he : c.length % 2 = 1 := by obtain ⟨x,hx⟩ := ho; omega
  simp only [canonical,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨hl,he⟩,fun i _ => ⟨hr i,hf i⟩⟩

end Erdos1045.Sine
