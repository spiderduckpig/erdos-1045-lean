module

public import Diameter.WordCuts
public import Diameter.WordCorrelation
public import Diameter.WordEdges
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Leaves and sign transitions

A vertex has exactly one diameter partner precisely at a transition
from negative to positive. Each change in a half-period gives one
such vertex. In particular the number of leaves is odd, and having
exactly three is equivalent to admitting a positive three-run word.
-/

@[expose] public section

namespace Erdos1045.Word

open Finset

/-- All vertices with a unique diameter partner. -/
noncomputable def leaves {n : ℕ} (z : Fin n → ℂ) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => ∃! j, ‖z i - z j‖ = 2)

theorem mem_leaves {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    i ∈ leaves z ↔ ∃! j, ‖z i - z j‖ = 2 := by
  classical
  simp [leaves]

variable {m a b : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

/-- First slots of positive runs in a full period. -/
def rises (s : Fin (2 * m) → Bool) : Finset (Fin (2 * m)) :=
  univ.filter (fun i => s (i - 1) = false ∧ s i = true)

@[simp] theorem mem_rises (i : Fin (2 * m)) :
    i ∈ rises s ↔ s (i - 1) = false ∧ s i = true := by simp [rises]

theorem Contacts.leaves_eq (h : Contacts s z) : leaves z = rises s := by
  have hm := NeZero.pos m
  have hn : (1 : Fin (2 * m)) ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
    contradiction
  ext i
  rw [mem_leaves, mem_rises]
  constructor
  · intro hu
    have he (j : Fin (2 * m)) (hj : Adj s i j) : j = i + half m :=
      hu.unique ((h i j).mpr hj) (h.opposite i)
    constructor
    · cases hi : s (i - 1)
      · rfl
      · have he' := he _ (.inr (.inr ⟨hi, rfl⟩))
        exact (hn (sub_eq_self.mp he')).elim
    · cases hi : s i
      · have he' := he _ (.inr (.inl ⟨hi, rfl⟩))
        exact (hn (add_eq_left.mp he')).elim
      · rfl
  · rintro ⟨hp, hi⟩
    refine ⟨i + half m, h.opposite i, fun j hj => ?_⟩
    simpa [Adj, hi, hp] using (h i j).mp hj

theorem cuts_eq_filter (s : Fin (2 * m) → Bool) :
    cuts s = (firstHalf m).filter (fun i => s (i - 1) ≠ s i) := by
  ext i
  simp

theorem Anti.card_rises (hs : Anti s) : (rises s).card = (cuts s).card := by
  rw [rises, cuts_eq_filter, card_filter, card_filter, sum_opposite]
  refine sum_congr rfl fun i _ => ?_
  rw [show i + half m - 1 = i - 1 + half m by abel, hs (i - 1), hs i]
  cases s (i - 1) <;> cases s i <;> decide

theorem Anti.card_cuts_shift (hs : Anti s) (t : Fin (2 * m)) :
    (cuts (fun i => s (i + t))).card = (cuts s).card := by
  rw [← (hs.shift t).card_rises, ← hs.card_rises]
  apply card_equiv (Equiv.addRight t)
  intro i
  change i ∈ rises (fun i => s (i + t)) ↔ i + t ∈ rises s
  rw [mem_rises, mem_rises, show i - 1 + t = i + t - 1 by abel]

open scoped Fin.NatCast in
theorem Anti.odd_cuts (hs : Anti s) : Odd (cuts s).card := by
  let f : Fin (2 * m) → ℕ := fun i => if s (i - 1) ≠ s i then 1 else 0
  have he : (cuts s).card = ∑ i ∈ range m, f (i : Fin (2 * m)) := by
    rw [cuts_eq_filter, card_filter]
    refine sum_bij (fun i _ => i.val) (fun i hi => mem_range.mpr ((mem_firstHalf i).mp hi))
      (fun _ _ _ _ he => Fin.ext he) ?_ ?_
    · intro j hj
      have hj' := mem_range.mp hj
      exact ⟨⟨j, by omega⟩, (mem_firstHalf _).mpr hj', rfl⟩
    · intro i _
      rw [show (i.val : Fin (2 * m)) = i by
        apply Fin.ext; rw [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt]]
  have hp (k : ℕ) :
      (∑ i ∈ range k, f (i : Fin (2 * m))) % 2 =
        if s ((k : Fin (2 * m)) - 1) = s (0 - 1) then 0 else 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.add_mod, ih, Nat.cast_succ, add_sub_cancel_right]
      unfold f
      cases s ((k : Fin (2 * m)) - 1) <;> cases s (k : Fin (2 * m)) <;>
        cases s (0 - 1) <;> decide
  have hm := NeZero.pos m
  have hhalf : (m : Fin (2 * m)) = half m := by
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), val_half]
  rw [Nat.odd_iff, he, hp, hhalf, show half m - 1 = 0 - 1 + half m by abel, hs (0 - 1)]
  simp

theorem Runs.three_cuts (h : Runs s a b) (ha : 0 < a) (hb : 0 < b) (hab : a + b < m) :
    (cuts s).card = 3 := by
  have hs := h.anti
  obtain ⟨t, ht⟩ := h
  rw [← hs.card_cuts_shift t, show (fun i => s (i + t)) = triple m a b from funext ht]
  apply three_cuts_iff.mpr
  exact ⟨0, ⟨a, by omega⟩, ⟨a + b, by omega⟩, ha, by change a < a + b; omega,
    cuts_triple ha hb hab⟩

theorem Contacts.odd_leaves (h : Contacts s z) (hs : Anti s) : Odd (leaves z).card := by
  rw [h.leaves_eq, hs.card_rises]
  exact hs.odd_cuts

theorem Contacts.three_leaves_iff (h : Contacts s z) (hs : Anti s) :
    (leaves z).card = 3 ↔
      ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = m ∧ Runs s a b := by
  rw [h.leaves_eq, hs.card_rises]
  refine ⟨hs.triple_of_three_cuts, ?_⟩
  rintro ⟨a, b, c, ha, hb, hc, hm, hr⟩
  exact hr.three_cuts ha hb (by omega)

theorem Contacts.leaves_balanced (h : Contacts s z) (hs : Balanced s) : (leaves z).card = 3 := by
  apply (h.three_leaves_iff hs.anti).mpr
  obtain ⟨a, b, c, ⟨ha, hb, hc, hm, _⟩, hr⟩ := hs
  exact ⟨a, b, c, ha, hb, hc, hm, hr⟩

end Erdos1045.Word
