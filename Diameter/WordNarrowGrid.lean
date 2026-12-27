module

public import Diameter.WordNarrow
public import Diameter.WordGridBounds
public import Diameter.WordSelection

/-!
# Diameter graphs at orders 34 to 126

No stationary candidate is needed to classify the diameter graph.
The full description of the optimizer then requires only the comparison
for the canonical sign word.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m : ℕ} [NeZero m] {x : Fin (2 * m) → ℂ}

theorem selects_finite (hl : 17 ≤ m) (hu : m ≤ 63) : Selects m :=
  selects_of_gridRegion hl hu (gridRegion (by omega) hu)

theorem contacts_balanced_finite (hl : 17 ≤ m) (hu : m ≤ 63)
    (ho : BoundaryOrder x) (hx : Optimal x) : ∃! s, Balanced s ∧ Contacts s x :=
  (selects_finite hl hu).ordered (by omega) (noLong_finite (by omega) hu) ho hx

theorem spaced_finite (hl : 17 ≤ m) (hu : m ≤ 63)
    (ho : BoundaryOrder x) (hx : Optimal x) : SpacedLeaves x :=
  (selects_finite hl hu).spaced (by omega) (noLong_finite (by omega) hu) ho hx

theorem canonical_order_finite (hl : 17 ≤ m) (hu : m ≤ 63) (hx : Optimal x) :
    ∃ e : Equiv.Perm (Fin (2 * m)), BoundaryOrder (x ∘ e) ∧ Canonical (x ∘ e) :=
  (selects_finite hl hu).canonical_order (by omega) (noLong_finite (by omega) hu) hx

theorem graph_finite (hl : 17 ≤ m) (hu : m ≤ 63) (hx : Optimal x) :
    ThreeLeaf x (2 * width m - 1) (2 * (m - 2 * width m) - 1) (2 * width m - 1) :=
  (selects_finite hl hu).graph (by omega) (noLong_finite (by omega) hu) hx

theorem canonical_optimal_finite (hl : 17 ≤ m) (hu : m ≤ 63) :
    ∃ z, Optimal z ∧ Realization (canonical m) z :=
  (selects_finite hl hu).exists_realization (by omega) (noLong_finite (by omega) hu)

theorem description_finite {y : Stationary.State (2 * m)}
    {L K : Secant.PairArray (2 * m)} {a₀ v : ℝ}
    (hl : 17 ≤ m) (hu : m ≤ 63) (hw : GridWinner m y L K a₀ v) :
    Description (m := m) (Stationary.points y) :=
  description_of_gridWinner (by omega) hu (selects_finite hl hu) hw

end Erdos1045.Word
