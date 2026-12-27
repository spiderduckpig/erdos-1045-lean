module

public import Diameter.MatrixJoint32Part05

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order32

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosedThrough112 : test Frame32.values 16 centers 0 112 = true := by
  have h100 : test Frame32.values 16 centers 0 100 = true := enclosedThrough100
  have r100 : test Frame32.values 16 centers 100 4 = true := by decide +kernel
  have h104 : test Frame32.values 16 centers 0 104 = true :=
    join (a := 0) (b := 100) (c := 4) h100 r100
  have r104 : test Frame32.values 16 centers 104 4 = true := by decide +kernel
  have h108 : test Frame32.values 16 centers 0 108 = true :=
    join (a := 0) (b := 104) (c := 4) h104 r104
  have r108 : test Frame32.values 16 centers 108 4 = true := by decide +kernel
  have h112 : test Frame32.values 16 centers 0 112 = true :=
    join (a := 0) (b := 108) (c := 4) h108 r108
  exact h112

end Erdos1045.SecantMatrix.Joint.Order32
