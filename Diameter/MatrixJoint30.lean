module

public import Diameter.MatrixJoint30Part05

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order30

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosed : test Frame30.values 15 centers 0 107 = true := by
  have h100 : test Frame30.values 15 centers 0 100 = true := enclosedThrough100
  have r100 : test Frame30.values 15 centers 100 4 = true := by decide +kernel
  have h104 : test Frame30.values 15 centers 0 104 = true :=
    join (a := 0) (b := 100) (c := 4) h100 r100
  have r104 : test Frame30.values 15 centers 104 3 = true := by decide +kernel
  have h107 : test Frame30.values 15 centers 0 107 = true :=
    join (a := 0) (b := 104) (c := 3) h104 r104
  exact h107

theorem valid : Secant.Joint.Checked 15 :=
  checked_of_test (m := 15) (by decide) (by decide) Frame30.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order30
