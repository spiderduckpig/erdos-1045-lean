module

public import Diameter.WordJointCheck
public import Diameter.SecantJointData
public import Diameter.FiltersSmall
import Diameter.BuildAfterIntervalPotentialProofA

/-!
# Simultaneous comparison of sign words at orders twenty-two through thirty-two
-/

@[expose] public section

namespace Erdos1045.Secant.Joint

open Filters (smallReps word)
open Word.Joint (check check_sound)

private def pass (m : ℕ) :=
  check m (ticks m).U (smallReps m).tail (ticks m).remain

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem pass11 : pass 11 = true := by decide +kernel
private theorem pass12 : pass 12 = true := by decide +kernel
private theorem pass13 : pass 13 = true := by decide +kernel
private theorem pass14 : pass 14 = true := by decide +kernel
private theorem pass15 : pass 15 = true := by decide +kernel
private theorem pass16 : pass 16 = true := by decide +kernel

private theorem passes {m : ℕ} (hl : 11 ≤ m) (hu : m ≤ 16) :
    pass m = true := by
  interval_cases m
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16

theorem compare {m x : ℕ} [NeZero m] (hl : 11 ≤ m) (hu : m ≤ 16)
    (hx : x ∈ (smallReps m).tail) :
    x ∈ (ticks m).remain ∨
      (∑ i : Fin m, ∑ j : Fin m, mat m i j * Secant.sign (word m x) i *
        Secant.sign (word m x) j) < (GridTrial.target (2 * m) : ℝ) :=
  check_sound (by omega : m ≤ 63) (passes hl hu) hx

theorem comparison_counts :
    ((List.range 6).map fun k => (smallReps (11+k)).tail.length).sum = 2374 ∧
    ((List.range 6).map fun k => (ticks (11+k)).remain.length).sum = 33 := by
  decide +kernel

end Erdos1045.Secant.Joint
