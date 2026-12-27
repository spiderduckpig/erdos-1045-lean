module

public import Diameter.MatrixJoint32Part06
import Diameter.BuildAfterSecantClose124

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order32

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosed : test Frame32.values 16 centers 0 114 = true := by
  have h112 : test Frame32.values 16 centers 0 112 = true := enclosedThrough112
  have r112 : test Frame32.values 16 centers 112 2 = true := by decide +kernel
  have h114 : test Frame32.values 16 centers 0 114 = true :=
    join (a := 0) (b := 112) (c := 2) h112 r112
  exact h114

theorem valid : Secant.Joint.Checked 16 :=
  checked_of_test (m := 16) (by decide) (by decide) Frame32.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order32
