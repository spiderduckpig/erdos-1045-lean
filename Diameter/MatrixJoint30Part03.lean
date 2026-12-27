module

public import Diameter.MatrixJoint30Part02

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order30

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosedThrough71 : test Frame30.values 15 centers 0 71 = true := by
  have h50 : test Frame30.values 15 centers 0 50 = true := enclosedThrough50
  have r50 : test Frame30.values 15 centers 50 8 = true := by decide +kernel
  have h58 : test Frame30.values 15 centers 0 58 = true :=
    join (a := 0) (b := 50) (c := 8) h50 r50
  have r58 : test Frame30.values 15 centers 58 7 = true := by decide +kernel
  have h65 : test Frame30.values 15 centers 0 65 = true :=
    join (a := 0) (b := 58) (c := 7) h58 r58
  have r65 : test Frame30.values 15 centers 65 6 = true := by decide +kernel
  have h71 : test Frame30.values 15 centers 0 71 = true :=
    join (a := 0) (b := 65) (c := 6) h65 r65
  exact h71

end Erdos1045.SecantMatrix.Joint.Order30
