module

public import Diameter.MatrixJoint24Part03

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order24

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosed : test Frame24.values 12 centers 0 86 = true := by
  have h71 : test Frame24.values 12 centers 0 71 = true := enclosedThrough71
  have r71 : test Frame24.values 12 centers 71 6 = true := by
    have u71 : test Frame24.values 12 centers 71 2 = true := by decide +kernel
    have u73 : test Frame24.values 12 centers 73 2 = true := by decide +kernel
    have u75 : test Frame24.values 12 centers 75 2 = true := by decide +kernel
    have v4 : test Frame24.values 12 centers 71 4 = true :=
      join (a := 71) (b := 2) (c := 2) u71 u73
    have v6 : test Frame24.values 12 centers 71 6 = true :=
      join (a := 71) (b := 4) (c := 2) v4 u75
    exact v6
  have h77 : test Frame24.values 12 centers 0 77 = true :=
    join (a := 0) (b := 71) (c := 6) h71 r71
  have r77 : test Frame24.values 12 centers 77 5 = true := by
    have u77 : test Frame24.values 12 centers 77 2 = true := by decide +kernel
    have u79 : test Frame24.values 12 centers 79 2 = true := by decide +kernel
    have u81 : test Frame24.values 12 centers 81 1 = true := by decide +kernel
    have v4 : test Frame24.values 12 centers 77 4 = true :=
      join (a := 77) (b := 2) (c := 2) u77 u79
    have v5 : test Frame24.values 12 centers 77 5 = true :=
      join (a := 77) (b := 4) (c := 1) v4 u81
    exact v5
  have h82 : test Frame24.values 12 centers 0 82 = true :=
    join (a := 0) (b := 77) (c := 5) h77 r77
  have r82 : test Frame24.values 12 centers 82 4 = true := by
    have u82 : test Frame24.values 12 centers 82 2 = true := by decide +kernel
    have u84 : test Frame24.values 12 centers 84 2 = true := by decide +kernel
    have v4 : test Frame24.values 12 centers 82 4 = true :=
      join (a := 82) (b := 2) (c := 2) u82 u84
    exact v4
  have h86 : test Frame24.values 12 centers 0 86 = true :=
    join (a := 0) (b := 82) (c := 4) h82 r82
  exact h86

theorem valid : Secant.Joint.Checked 12 :=
  checked_of_test (m := 12) (by decide) (by decide) Frame24.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order24
