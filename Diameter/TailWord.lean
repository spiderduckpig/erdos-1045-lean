module

public import Diameter.Defs
public import Diameter.TailSigns
public import Diameter.WordClass
import Diameter.BuildGroup0099

/-!
# A near antiperiod of every balanced triple

A translation by the repeated run length exchanges the two signs away
from a single antipodal pair. This yields a uniform bound on the first
Fourier coefficient.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Word

variable {m : ℕ} [NeZero m]

/-- Shift by the repeated run length of the balanced triple. -/
def runShift (m : ℕ) [NeZero m] : Fin (2 * m) :=
  ⟨width m, by have := NeZero.ne m; unfold width; omega⟩

/-- The possible mismatch in the first half of the canonical word. -/
def exceptionSlot (m : ℕ) [NeZero m] : Fin (2 * m) :=
  ⟨if 3 * width m < m then width m else width m - 1,
    by have := NeZero.ne m; unfold width; split <;> omega⟩

theorem canonical_exception (hm : 3 ≤ m) (i : Fin (2 * m))
    (hi : canonical m (i + runShift m) ≠ !(canonical m i)) :
    i = exceptionSlot m ∨ i = exceptionSlot m + half m := by
  by_contra! bad
  obtain ⟨hb, hb'⟩ := bad
  have h₁ : i.val ≠ (exceptionSlot m).val := fun e => hb (Fin.ext e)
  have h₂ : i.val ≠ (exceptionSlot m + half m).val := fun e => hb' (Fin.ext e)
  have hslot : (exceptionSlot m).val < m := by
    change (if 3 * width m < m then width m else width m - 1) < m
    unfold width
    split <;> omega
  rw [val_add_half, ite_eq_left hslot] at h₂
  apply hi
  symm
  rw [sign_flip_iff, canonical_true, canonical_true, Fin.val_add_eq_ite]
  rw [show (runShift m).val = width m from rfl]
  by_cases h : 3 * width m < m
  · have he : (exceptionSlot m).val = width m := ite_eq_left h
    rw [he] at h₁ h₂
    unfold width at h₁ h₂ h ⊢
    split <;> omega
  · have he : (exceptionSlot m).val = width m - 1 := ite_eq_right h
    rw [he] at h₁ h₂
    unfold width at h₁ h₂ h ⊢
    split <;> omega

theorem balanced_exceptions {s : Fin (2 * m) → Bool} (hm : 3 ≤ m) (hs : Balanced s) :
    changes (fun i => s (i + runShift m)) (fun i => !(s i)) ≤ 2 := by
  obtain ⟨t, ht⟩ := hs.to_canonical
  let E : Finset (Fin (2 * m)) := {exceptionSlot m + t, exceptionSlot m + half m + t}
  have he : E.card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_singleton])
  refine le_trans (Finset.card_le_card ?_) he
  intro i hi
  have hdiff : s (i + runShift m) ≠ !(s i) := (Finset.mem_filter.mp hi).2
  have hcan : canonical m (i - t + runShift m) ≠ !(canonical m (i - t)) := by
    rw [← ht, ← ht, add_right_comm (i - t) (runShift m), sub_add_cancel]
    exact hdiff
  simp only [E, Finset.mem_insert, Finset.mem_singleton]
  exact (canonical_exception hm (i - t) hcan).imp sub_eq_iff_eq_add.mp sub_eq_iff_eq_add.mp

/-- For a character with nonnegative real part at the repeated run length,
every balanced word has Fourier coefficient at most six times the mesh weight. -/
theorem balanced_mode {h A : ℝ} {u : Fin (2 * m) → ℂ}
    (hm : 3 ≤ m) (hh : 0 ≤ h) (ha : 0 ≤ A) (hA : A ≤ 1.571)
    (hu : ∀ i, ‖u i‖ = 1) (hchar : ∀ i j, u (i + j) = u i * u j)
    (hr : 0 ≤ (u (runShift m)).re)
    {s : Fin (2 * m) → Bool} (hs : Balanced s) :
    ‖mode h A u s‖ ≤ 6 * h :=
  mode_anti_shift hh ha hA hu s (Equiv.addRight (runShift m))
    (fun i => (hchar i (runShift m)).trans (mul_comm _ _))
    (hu _) hr (balanced_exceptions hm hs)

end Erdos1045.Tail
