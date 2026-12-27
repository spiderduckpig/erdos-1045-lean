module

public import Diameter.Defs
public import Diameter.IntervalAggregate
import Diameter.BuildAfterIntervalMirror

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

def finalInput (n k : ℕ) : Input :=
  ⟨(table n).D, (table n).U, angleCap n k, alpha n k⟩

def AllMiddle (n : ℕ) : Prop :=
  QI.allN (fun j ↦ decide (Check n (j+2) (finalInput n (j+2)))) (n/2-2) = true

instance (n : ℕ) : Decidable (AllMiddle n) := by unfold AllMiddle; infer_instance

theorem AllMiddle.get {n k : ℕ} (h : AllMiddle n) (hl : 2 ≤ k) (hu : k < n / 2) :
    Check n k (finalInput n k) := by
  have hj := of_decide_eq_true (QI.allN_iff.mp h (k-2) (by omega))
  rwa [Nat.sub_add_cancel hl] at hj

theorem AllMiddle.angle {n k : ℕ} [NeZero n] {z : Fin n → ℂ}
    (h : AllMiddle n) (hc : nodesOK (circle n) n)
    (ho : BoundaryOrder z) (hg : Word.Gauge z) (hz : Optimal z)
    (hd : Cone.alignment z (regular n) ≤ ((table n).D : ℝ))
    (he : Perimeter.V z 1 1 ≤ ((table n).U : ℝ))
    (hk : 2 ≤ k) (hk' : k < n / 2) (i : Fin n) :
    |(Cone.ratio z k i).arg| ≤ (angleCap n k : ℝ) :=
  (h.get hk hk').angle (by omega) (by omega) hc ho hg hz hd he i

end Erdos1045.GridAngle.Ticks
