module

public import Diameter.MatrixJoint24Part03

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order24

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosed : test Frame24.values 12 centers 0 86 = true := by
  have h71 : test Frame24.values 12 centers 0 71 = true := enclosedThrough71
  have r71 : test Frame24.values 12 centers 71 6 = true := by decide +kernel
  have h77 : test Frame24.values 12 centers 0 77 = true :=
    join (a := 0) (b := 71) (c := 6) h71 r71
  have r77 : test Frame24.values 12 centers 77 5 = true := by decide +kernel
  have h82 : test Frame24.values 12 centers 0 82 = true :=
    join (a := 0) (b := 77) (c := 5) h77 r77
  have r82 : test Frame24.values 12 centers 82 4 = true := by decide +kernel
  have h86 : test Frame24.values 12 centers 0 86 = true :=
    join (a := 0) (b := 82) (c := 4) h82 r82
  exact h86

theorem valid : Secant.Joint.Checked 12 :=
  checked_of_test (m := 12) (by decide) (by decide) Frame24.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order24
