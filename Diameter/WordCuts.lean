module

public import Diameter.WordClass
public import Mathlib.Data.Finset.Card
import Diameter.BuildAfterConeField

/-!
# Recovering the sign runs from transition slots

Three transition slots in one half-period force a three-run word.
Their successive cyclic separations are exactly the run lengths,
including a possible transition across the end of the index interval.
-/

@[expose] public section

namespace Erdos1045.Word

open Finset

variable {m a b : ℕ} [NeZero m] {s u : Fin (2 * m) → Bool}

/-- Indices beginning a new run, using the first half as representatives. -/
def cuts (s : Fin (2 * m) → Bool) : Finset (Fin (2 * m)) :=
  univ.filter (fun i => i.val < m ∧ s (i - 1) ≠ s i)

@[simp] theorem mem_cuts (i : Fin (2 * m)) :
    i ∈ cuts s ↔ i.val < m ∧ s (i - 1) ≠ s i := by simp [cuts]

theorem change_on_half {i : Fin (2 * m)} (hi : i.val < m) :
    s (i - 1) ≠ s i ↔ i ∈ cuts s := by simp [hi]

theorem Anti.change_half (hs : Anti s) (i : Fin (2 * m)) :
    s (i + half m - 1) ≠ s (i + half m) ↔ s (i - 1) ≠ s i := by
  rw [show i + half m - 1 = i - 1 + half m by abel, hs, hs]
  simp

theorem Anti.change_iff (hs : Anti s) (i : Fin (2 * m)) :
    s (i - 1) ≠ s i ↔ (if i.val < m then i else i + half m) ∈ cuts s := by
  split
  · exact change_on_half ‹_›
  · rw [← hs.change_half, change_on_half]
    rw [val_add_half, ite_eq_right ‹_›]
    omega

private theorem bool_of_change {x y z : Bool} (he : x ≠ y ↔ x ≠ z) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem Anti.eq_of_cuts (hs : Anti s) (hu : Anti u)
    (h₀ : s 0 = u 0) (he : cuts s = cuts u) : s = u := by
  have h (k : ℕ) (i : Fin (2 * m)) (hk : i.val = k) (hi : i.val < m) : s i = u i := by
    induction k generalizing i with
    | zero =>
      rw [show i = 0 from Fin.ext hk]
      exact h₀
    | succ k ih =>
      have hn : i ≠ 0 := by intro hi; rw [hi, Fin.val_zero] at hk; omega
      have hp : (i - 1).val = k := by rw [Fin.val_sub_one_of_ne_zero hn]; omega
      have hc : s (i - 1) ≠ s i ↔ u (i - 1) ≠ u i := by
        rw [change_on_half hi, he, ← change_on_half hi]
      rw [ih (i - 1) hp (by omega)] at hc
      exact bool_of_change hc
  exact hs.ext hu (fun i hi => h i.val i rfl hi)

theorem triple_zero (ha : 0 < a) : triple m a b 0 = true := by
  have hm := NeZero.pos m
  rw [triple_true, Fin.val_zero]
  exact .inl ⟨hm, .inl ha⟩

theorem triple_change (ha : 0 < a) (hb : 0 < b) (hab : a + b < m)
    {i : Fin (2 * m)} (hi : i.val < m) :
    triple m a b (i - 1) ≠ triple m a b i ↔
      i.val = 0 ∨ i.val = a ∨ i.val = a + b := by
  rw [Ne, sign_eq_iff, triple_true, triple_true]
  by_cases hn : i = 0
  · subst i
    rw [show (0 : Fin (2 * m)) - 1 = (0 : Fin (2 * m)).rev by rw [rev_slot, neg_zero],
      Fin.val_rev, Fin.val_zero]
    omega
  · have hne : i.val ≠ 0 := fun h => hn (Fin.ext h)
    rw [Fin.val_sub_one_of_ne_zero hn]
    omega

theorem cuts_triple (ha : 0 < a) (hb : 0 < b) (hab : a + b < m) :
    cuts (triple m a b) = {0, ⟨a, by omega⟩, ⟨a + b, by omega⟩} := by
  ext i
  simp only [mem_cuts, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_zero]
  by_cases hi : i.val < m
  · rw [triple_change ha hb hab hi]
    exact and_iff_right hi
  · omega

theorem Anti.runs_of_changes (hs : Anti s) (ha : 0 < a) (hb : 0 < b) (hab : a + b < m)
    (t : Fin (2 * m))
    (h : ∀ i : Fin (2 * m), i.val < m →
      (s (i + t - 1) ≠ s (i + t) ↔ i.val = 0 ∨ i.val = a ∨ i.val = a + b)) :
    Runs s a b := by
  have ht : cuts (fun i => s (i + t)) = cuts (triple m a b) := by
    ext i
    rw [mem_cuts, mem_cuts, show i - 1 + t = i + t - 1 by abel]
    by_cases hi : i.val < m
    · rw [triple_change ha hb hab hi, h i hi]
    · simp [hi]
  cases h₀ : s t
  · have hcut : cuts (fun i => s (i + (t + half m))) = cuts (fun i => s (i + t)) := by
      ext i
      simp only [mem_cuts, ← add_assoc, hs (i - 1 + t), hs (i + t)]
      simp
    refine ⟨t + half m, congrFun ((hs.shift _).eq_of_cuts (anti_triple m a b) ?_ (hcut.trans ht))⟩
    rw [zero_add, hs, h₀, triple_zero ha]
    rfl
  · refine ⟨t, congrFun ((hs.shift _).eq_of_cuts (anti_triple m a b) ?_ ht)⟩
    rw [zero_add, h₀, triple_zero ha]

/-- Cyclic differences between the three cuts give all three lengths. -/
theorem Anti.runs_of_cuts (hs : Anti s) {i j k : Fin (2 * m)}
    (hij : i < j) (hjk : j < k) (h : cuts s = {i, j, k}) :
    Runs s (j.val - i.val) (k.val - j.val) := by
  have hk : k.val < m := ((mem_cuts k).mp (by rw [h]; simp)).1
  apply hs.runs_of_changes (by omega) (by omega) (by omega) i
  intro x hx
  rw [hs.change_iff, h]
  simp only [mem_insert, mem_singleton, Fin.ext_iff]
  have hx' : (x + i).val = x.val + i.val := Fin.val_add_eq_of_add_lt (by omega)
  split
  · omega
  · rw [val_add_half, hx']
    split <;> omega

theorem three_cuts_iff :
    (cuts s).card = 3 ↔ ∃ i j k, i < j ∧ j < k ∧ cuts s = {i, j, k} := by
  rw [card_eq_three]
  constructor
  · rintro ⟨i, j, k, h₁, h₂, h₃, h⟩
    have hsort : i < j ∧ j < k ∨ i < k ∧ k < j ∨ j < i ∧ i < k ∨
        j < k ∧ k < i ∨ k < i ∧ i < j ∨ k < j ∧ j < i := by omega
    rcases hsort with h' | h' | h' | h' | h' | h' <;>
      refine ⟨_, _, _, h'.1, h'.2, ?_⟩ <;>
      rw [h] <;> ext x <;> simp [or_comm, or_left_comm]
  · rintro ⟨i, j, k, hi, hj, h⟩
    exact ⟨i, j, k, hi.ne, (hi.trans hj).ne, hj.ne, h⟩

theorem Anti.triple_of_three_cuts (hs : Anti s) (h : (cuts s).card = 3) :
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = m ∧ Runs s a b := by
  obtain ⟨i, j, k, hij, hjk, he⟩ := three_cuts_iff.mp h
  have hk : k.val < m := ((mem_cuts k).mp (by rw [he]; simp)).1
  exact ⟨j.val - i.val, k.val - j.val, m - k.val + i.val, by omega, by omega, by omega, by omega,
    hs.runs_of_cuts hij hjk he⟩

end Erdos1045.Word
