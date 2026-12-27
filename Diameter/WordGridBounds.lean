module

public import Diameter.WordGridRegion
public import Diameter.WordLocalized
public import Diameter.SecantAllRegions
import Diameter.BuildGroup0409

/-!
# Geometric hypotheses for the finite grid

Every optimal realization in the positive gauge satisfies the grid
bounds used in the quadratic comparisons.
-/

@[expose] public section

namespace Erdos1045.Word

open GridAngle Secant

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

theorem gridRegion (hl : 8 ≤ m) (hu : m ≤ 63) : GridRegion m :=
  Secant.region (Cone.Plain.localizes_all hl hu) hl hu

theorem noLong_finite (hl : 8 ≤ m) (hu : m ≤ 63) : NoLong m :=
  (Cone.Plain.localizes_all hl hu).noLong hl hu

theorem Realization.gridLocalized (h : Realization s z) (hz : Optimal z)
    (hl : 8 ≤ m) (hu : m ≤ 63) :
    Localized s grid mid z (table (2 * m)).tau (table (2 * m)).delta
      (angles (2 * m)) (radii (2 * m)) :=
  (gridRegion hl hu).localized hz h

variable {L K : PairArray (2 * m)} {a₀ v : ℝ} {y : Stationary.State (2 * m)}

/-- Once the optimizer lies in the balanced orbit, the winning comparison
already gives the value, uniqueness and all geometric consequences. -/
theorem description_of_gridWinner (hl : 8 ≤ m) (hu : m ≤ 63)
    (hs : Selects m) (hw : GridWinner m y L K a₀ v) :
    Description (m := m) (Stationary.points y) :=
  description_secant (by omega) (noLong_finite hl hu) hs (gridRegion hl hu) hw

theorem description_of_gridLosers (hl : 8 ≤ m) (hu : m ≤ 16)
    (hw : GridWinner m y L K a₀ v)
    (he : ∀ x ∈ (Filters.smallReps m).tail, GridLoser m x) :
    Description (m := m) (Stationary.points y) :=
  description_secant_small hl hu (noLong_finite hl (by omega)) (gridRegion hl (by omega)) hw he

end Erdos1045.Word
