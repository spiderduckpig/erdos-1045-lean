module

public import Diameter.WordJointFinite

/-!
# Exact survivors of the common comparison
-/

@[expose] public section

namespace Erdos1045.Secant.Joint

open Filters (smallReps word)
open Word.Joint (below below_sound)

/-- Reapply the scalar test to the proposed exceptions. -/
def remaining (m : ℕ) : List ℕ :=
  (ticks m).remain.filter fun x => !(below m (ticks m).U x)

theorem refined_compare {m x : ℕ} [NeZero m] (hl : 11 ≤ m) (hu : m ≤ 16)
    (hx : x ∈ (smallReps m).tail) :
    x ∈ remaining m ∨
      (∑ i : Fin m, ∑ j : Fin m, mat m i j * Secant.sign (word m x) i *
        Secant.sign (word m x) j) < (GridTrial.target (2 * m) : ℝ) := by
  rcases compare hl hu hx with h | h
  · cases he : below m (ticks m).U x with
    | false => exact .inl (List.mem_filter.mpr ⟨h, by simp [he]⟩)
    | true => exact .inr (below_sound (by omega : m ≤ 63) he)
  · exact .inr h

theorem remaining_count :
    ((List.range 6).map fun k => (remaining (11+k)).length).sum = 32 := by
  decide +kernel

theorem remaining_eleven : remaining 11 =
    [56, 184, 104, 216, 48, 88, 92, 52, 24, 80, 40, 32, 16] := by
  decide +kernel

end Erdos1045.Secant.Joint
