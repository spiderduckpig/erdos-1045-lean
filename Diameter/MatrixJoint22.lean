module

public import Diameter.MatrixJoint22Part03

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order22

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosed : test Frame22.values 11 centers 0 79 = true := by
  have h71 : test Frame22.values 11 centers 0 71 = true := enclosedThrough71
  have r71 : test Frame22.values 11 centers 71 6 = true := by
    have u71 : test Frame22.values 11 centers 71 2 = true := by decide +kernel
    have u73 : test Frame22.values 11 centers 73 2 = true := by decide +kernel
    have u75 : test Frame22.values 11 centers 75 2 = true := by decide +kernel
    have v4 : test Frame22.values 11 centers 71 4 = true :=
      join (a := 71) (b := 2) (c := 2) u71 u73
    have v6 : test Frame22.values 11 centers 71 6 = true :=
      join (a := 71) (b := 4) (c := 2) v4 u75
    exact v6
  have h77 : test Frame22.values 11 centers 0 77 = true :=
    join (a := 0) (b := 71) (c := 6) h71 r71
  have r77 : test Frame22.values 11 centers 77 2 = true := by decide +kernel
  have h79 : test Frame22.values 11 centers 0 79 = true :=
    join (a := 0) (b := 77) (c := 2) h77 r77
  exact h79

theorem valid : Secant.Joint.Checked 11 :=
  checked_of_test (m := 11) (by decide) (by decide) Frame22.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order22
