module

public import Diameter.WordFilter
public import Diameter.FiltersSmall
public import Diameter.FiltersProofMedium
import Diameter.BuildAfterBoxSampleV

/-!
# Applying the finite orbit tables

The first table entry always describes a balanced word. Exclusion of
the remaining entries therefore suffices. Orders 16 to 32 need no
hypothesis on the model loss.
-/

@[expose] public section

namespace Erdos1045.Word

open Filters

theorem first_small {m : ℕ} (hl : 8 ≤ m) (hu : m ≤ 16) :
    (smallReps m).head? = some (firstCode m) := by
  have hm : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨
      m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem first_medium {m : ℕ} (hl : 17 ≤ m) (hu : m ≤ 20) :
    (mediumReps m).head? = some (firstCode m) := by
  have hm : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 := by omega
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

theorem Realization.balanced_small (h : Realization s z) (ho : Optimal z)
    (hl : 8 ≤ m) (hu : m ≤ 16) (hex : ∀ r ∈ (smallReps m).tail, Excluded m r) :
    Balanced s :=
  h.balanced_of_tail (by omega) ho (first_small hl hu)
    (fun x hx _ => cover_small hl hu x hx) hex

theorem Realization.balanced_medium (h : Realization s z) (ho : Optimal z)
    (hl : 17 ≤ m) (hu : m ≤ 20)
    (hloss : ((2 * m : ℕ) : ℝ) ^ 2 * (Box.score (Word.canonical m) - Box.score s) <
      (cutoff (2 * m) : ℝ))
    (hex : ∀ r ∈ (mediumReps m).tail, Excluded m r) : Balanced s := by
  apply h.balanced_of_tail (by omega) ho (first_medium hl hu) _ hex
  intro x hx he
  apply cover_medium hl hu x hx
  rwa [loss, he]

end Erdos1045.Word
