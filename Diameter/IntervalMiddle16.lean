module

public import Diameter.Defs
public import Diameter.IntervalLayerCheck
public import Diameter.IntervalNodesA

@[expose] public section

namespace Erdos1045.GridAngle.At16

open Ticks

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_middle : AllMiddle 16 := by decide +kernel

theorem middle {z : Fin 16 → ℂ} {k : ℕ}
    (ho : BoundaryOrder z) (hg : Word.Gauge z) (hz : Optimal z)
    (hd : Cone.alignment z (regular 16) ≤ ((table 16).D : ℝ))
    (he : Perimeter.V z 1 1 ≤ ((table 16).U : ℝ))
    (hk : 2 ≤ k) (hk' : k < 8) (i : Fin 16) :
    |(Cone.ratio z k i).arg| ≤ (angleCap 16 k : ℝ) :=
  checked_middle.angle circle16 ho hg hz hd he hk hk' i

end Erdos1045.GridAngle.At16
