module

public import Diameter.MatrixJoint30Part04

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order30

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosedThrough100 : test Frame30.values 15 centers 0 100 = true := by
  have h87 : test Frame30.values 15 centers 0 87 = true := enclosedThrough87
  have r87 : test Frame30.values 15 centers 87 5 = true := by decide +kernel
  have h92 : test Frame30.values 15 centers 0 92 = true :=
    join (a := 0) (b := 87) (c := 5) h87 r87
  have r92 : test Frame30.values 15 centers 92 4 = true := by decide +kernel
  have h96 : test Frame30.values 15 centers 0 96 = true :=
    join (a := 0) (b := 92) (c := 4) h92 r92
  have r96 : test Frame30.values 15 centers 96 4 = true := by decide +kernel
  have h100 : test Frame30.values 15 centers 0 100 = true :=
    join (a := 0) (b := 96) (c := 4) h96 r96
  exact h100

end Erdos1045.SecantMatrix.Joint.Order30
