module

public import Diameter.WordLeaves

/-!
# Exact periods of the canonical word

The three leaves single out three possible images for the first
vertex. A nonzero shift preserving all three can exist only when
they are equally spaced.
-/

@[expose] public section

namespace Erdos1045.Word

open Finset

variable {m : ℕ} [NeZero m]

/-- The cyclic shifts preserving the balanced word. -/
def allowedTurns (m : ℕ) [NeZero m] : Finset (Fin (2 * m)) :=
  if 3 ∣ m then {0, third m, third m + third m} else {0}

theorem mem_allowedTurns (t : Fin (2 * m)) :
    t ∈ allowedTurns m ↔ t = 0 ∨ 3 ∣ m ∧ (t = third m ∨ t = third m + third m) := by
  by_cases hm : 3 ∣ m <;> simp [allowedTurns, hm]

theorem card_allowedTurns (m : ℕ) [NeZero m] :
    (allowedTurns m).card = if 3 ∣ m then 3 else 1 := by
  by_cases hm : 3 ∣ m
  · have h₁ := third_ne_zero hm
    have h₂ : third m + third m ≠ 0 := by
      intro h
      have ht := third_triple hm
      rw [h, zero_add] at ht
      contradiction
    have h₃ : third m ≠ third m + third m := by
      intro h
      exact h₁ (add_eq_left.mp h.symm)
    simp [allowedTurns, hm, Ne.symm h₁, Ne.symm h₂, h₃]
  · simp [allowedTurns, hm]

theorem canonical_rises (hm : 3 ≤ m) (i : Fin (2 * m)) :
    i ∈ rises (canonical m) ↔
      i.val = 0 ∨ i.val = m - width m ∨ i.val = m + width m := by
  have hb (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> decide
  rw [mem_rises, hb, canonical_true, canonical_true]
  unfold width
  by_cases hi : i = 0
  · subst i
    rw [show (0 : Fin (2 * m)) - 1 = (0 : Fin (2 * m)).rev by rw [rev_slot, neg_zero],
      Fin.val_rev, Fin.val_zero]
    omega
  · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    rw [Fin.val_sub_one_of_ne_zero hi]
    omega

theorem canonical_period_iff (hm : 3 ≤ m) (t : Fin (2 * m)) :
    (∀ i, canonical m (i + t) = canonical m i) ↔ t ∈ allowedTurns m := by
  rw [mem_allowedTurns]
  constructor
  · intro h
    have step (i : Fin (2 * m)) (hi : i ∈ rises (canonical m)) :
        i + t ∈ rises (canonical m) := by
      rw [mem_rises, show i + t - 1 = i - 1 + t by abel, h, h]
      exact (mem_rises i).mp hi
    have hz : (0 : Fin (2 * m)) ∈ rises (canonical m) := (canonical_rises hm _).mpr (.inl rfl)
    have ht := step 0 hz
    rw [zero_add] at ht
    have ht₂ := step t ht
    rw [canonical_rises hm] at ht ht₂
    rw [Fin.val_add_eq_ite] at ht₂
    by_cases h₀ : t = 0
    · exact .inl h₀
    have hn : t.val ≠ 0 := fun h => h₀ (Fin.ext h)
    have hdiv : m = 3 * width m := by
      unfold width at *
      split at ht₂ <;> omega
    refine .inr ⟨⟨_, hdiv⟩, ?_⟩
    rw [Fin.ext_iff, Fin.ext_iff (a := t) (b := third m + third m), val_third,
      Fin.val_add_eq_ite, val_third]
    split <;> omega
  · rintro (rfl | ⟨hd, rfl | rfl⟩)
    · intro i; rw [add_zero]
    · exact canonical_third hd _ rfl
    · intro i
      rw [← add_assoc, canonical_third hd (third m) rfl, canonical_third hd (third m) rfl]

theorem canonical_diameter_shift {z : Fin (2 * m) → ℂ} (hm : 3 ≤ m)
    (hz : Contacts (canonical m) z) (t : Fin (2 * m)) :
    Contacts (canonical m) (fun i => z (i + t)) ↔ t ∈ allowedTurns m := by
  rw [← canonical_period_iff hm]
  constructor
  · intro h
    exact congrFun (Contacts.unique (by omega) (hz.shift t) h)
  · intro he
    exact (show (fun i => canonical m (i + t)) = canonical m from funext he) ▸ hz.shift t

end Erdos1045.Word
