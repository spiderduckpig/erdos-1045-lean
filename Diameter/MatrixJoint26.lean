module

public import Diameter.MatrixJoint26Part04
import Diameter.BuildGroup0394

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order26

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosed : test Frame26.values 13 centers 0 93 = true := by
  have h87 : test Frame26.values 13 centers 0 87 = true := enclosedThrough87
  have r87 : test Frame26.values 13 centers 87 6 = true := by
    have u87 : test Frame26.values 13 centers 87 2 = true := by decide +kernel
    have u89 : test Frame26.values 13 centers 89 2 = true := by decide +kernel
    have u91 : test Frame26.values 13 centers 91 2 = true := by decide +kernel
    have v4 : test Frame26.values 13 centers 87 4 = true :=
      join (a := 87) (b := 2) (c := 2) u87 u89
    have v6 : test Frame26.values 13 centers 87 6 = true :=
      join (a := 87) (b := 4) (c := 2) v4 u91
    exact v6
  have h93 : test Frame26.values 13 centers 0 93 = true :=
    join (a := 0) (b := 87) (c := 6) h87 r87
  exact h93

theorem valid : Secant.Joint.Checked 13 :=
  checked_of_test (m := 13) (by decide) (by decide) Frame26.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order26
