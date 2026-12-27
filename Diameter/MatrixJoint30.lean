module

public import Diameter.MatrixJoint30Part05

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order30

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosed : test Frame30.values 15 centers 0 107 = true := by
  have h100 : test Frame30.values 15 centers 0 100 = true := enclosedThrough100
  have r100 : test Frame30.values 15 centers 100 4 = true := by
    have u100 : test Frame30.values 15 centers 100 1 = true := by decide +kernel
    have u101 : test Frame30.values 15 centers 101 1 = true := by decide +kernel
    have u102 : test Frame30.values 15 centers 102 1 = true := by decide +kernel
    have u103 : test Frame30.values 15 centers 103 1 = true := by decide +kernel
    have v2 : test Frame30.values 15 centers 100 2 = true :=
      join (a := 100) (b := 1) (c := 1) u100 u101
    have v3 : test Frame30.values 15 centers 100 3 = true :=
      join (a := 100) (b := 2) (c := 1) v2 u102
    have v4 : test Frame30.values 15 centers 100 4 = true :=
      join (a := 100) (b := 3) (c := 1) v3 u103
    exact v4
  have h104 : test Frame30.values 15 centers 0 104 = true :=
    join (a := 0) (b := 100) (c := 4) h100 r100
  have r104 : test Frame30.values 15 centers 104 3 = true := by
    have u104 : test Frame30.values 15 centers 104 1 = true := by decide +kernel
    have u105 : test Frame30.values 15 centers 105 1 = true := by decide +kernel
    have u106 : test Frame30.values 15 centers 106 1 = true := by decide +kernel
    have v2 : test Frame30.values 15 centers 104 2 = true :=
      join (a := 104) (b := 1) (c := 1) u104 u105
    have v3 : test Frame30.values 15 centers 104 3 = true :=
      join (a := 104) (b := 2) (c := 1) v2 u106
    exact v3
  have h107 : test Frame30.values 15 centers 0 107 = true :=
    join (a := 0) (b := 104) (c := 3) h104 r104
  exact h107

theorem valid : Secant.Joint.Checked 15 :=
  checked_of_test (m := 15) (by decide) (by decide) Frame30.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order30
