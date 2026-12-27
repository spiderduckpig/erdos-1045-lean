module

public import Diameter.GraphPairDefs
public import Diameter.StationarySlots
public import Diameter.StationaryBoxes
import Diameter.BuildGroup0380

/-! # Boundary order and strict noncontact bounds -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary

variable {n : ℕ}

namespace Grid

def checkBoundary (Y : Input n) : Bool :=
  onFin fun i => onFin fun j => onFin fun k => decide (i < j → j < k →
    0 < (((vertexBox Y j - vertexBox Y i).conj * (vertexBox Y k - vertexBox Y i)).im.lo))

theorem boundary_of_check {Y : Input n} {x : State n}
    (hx : x ∈ Metric.closedBall (decode Y) radius)
    (h : checkBoundary Y = true) : BoundaryOrder (points x) := by
  intro i j k hij hjk
  have h₀ := of_decide_eq_true (onFin_sound (onFin_sound (onFin_sound h i) j) k)
  have hb := holds_vertexBox hx
  rw [orient_eq_im]
  exact (((hb j).sub (hb i)).conj.mul ((hb k).sub (hb i))).2.pos (h₀ hij hjk)

end Grid

theorem slots_lt_of_contact [NeZero n] {z : Fin n → ℂ} {c : List ℕ} (s : Sine.Seed z c)
    (hf : Feasible z) (i j : Fin n)
    (hc : ‖s.slotsFn i - s.slotsFn j‖ = 1 ↔ Sine.Contact c i.val j.val = true)
    (h : Sine.Contact c i.val j.val = false) : ‖s.slotsFn i - s.slotsFn j‖ < 1 := by
  obtain ⟨σ,hσ⟩ := s.represents
  have hl : ‖s.slotsFn i - s.slotsFn j‖ ≤ 1 := by
    rw [hσ]
    linarith only [hf (σ i) (σ j)]
  exact lt_of_le_of_ne hl fun he => Bool.false_ne_true (h.symm.trans (hc.mp he))

end Erdos1045.Stationary
