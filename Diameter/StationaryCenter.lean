module

public import Diameter.StationarySelected

/-! # Applying an independent matrix certificate to a selected center -/

@[expose] public section

noncomputable section

open Metric

namespace Erdos1045.Stationary.Selected

variable {m : ℕ} [NeZero m] (r : Selected m) {Y : Grid.Input (2*m)}

theorem mem_of_center (h : r.center = Y) :
    r.root ∈ closedBall (Grid.decode Y) radius := by
  rw [← h]
  exact closedBall_subset_closedBall (by norm_num [Grid.tightRadius,radius] :
    Grid.tightRadius ≤ radius) r.tight

theorem unique_at_center (h : r.center = Y) {x : State (2*m)}
    (hx : x ∈ closedBall (Grid.decode Y) radius)
    (hk : kkt (Word.endpoints (Word.canonical m)) (regular (2*m)) x = 0) : x = r.root := by
  rw [← h] at hx
  exact r.unique x hx hk

theorem root_eq_of_center_eq {q : Selected m} (h : r.center = q.center) : r.root = q.root :=
  q.unique r.root (r.mem_of_center h) r.stationary

theorem value_eq_of_center_eq {q : Selected m} (h : r.center = q.center) : r.value = q.value := by
  rw [value,value,r.root_eq_of_center_eq h]

end Erdos1045.Stationary.Selected
