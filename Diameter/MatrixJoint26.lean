module

public import Diameter.MatrixJoint26Part04
import Diameter.BuildAfterSecantClose112

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order26

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosed : test Frame26.values 13 centers 0 93 = true := by
  have h87 : test Frame26.values 13 centers 0 87 = true := enclosedThrough87
  have r87 : test Frame26.values 13 centers 87 6 = true := by decide +kernel
  have h93 : test Frame26.values 13 centers 0 93 = true :=
    join (a := 0) (b := 87) (c := 6) h87 r87
  exact h93

theorem valid : Secant.Joint.Checked 13 :=
  checked_of_test (m := 13) (by decide) (by decide) Frame26.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order26
