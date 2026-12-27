module

public import Diameter.MatrixJoint30Part01

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order30

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosedThrough50 : test Frame30.values 15 centers 0 50 = true := by
  have r0 : test Frame30.values 15 centers 0 29 = true := by decide +kernel
  have r29 : test Frame30.values 15 centers 29 12 = true := by decide +kernel
  have h41 : test Frame30.values 15 centers 0 41 = true :=
    join (a := 0) (b := 29) (c := 12) r0 r29
  have r41 : test Frame30.values 15 centers 41 9 = true := by decide +kernel
  have h50 : test Frame30.values 15 centers 0 50 = true :=
    join (a := 0) (b := 41) (c := 9) h41 r41
  exact h50

end Erdos1045.SecantMatrix.Joint.Order30
