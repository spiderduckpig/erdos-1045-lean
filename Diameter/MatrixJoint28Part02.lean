module

public import Diameter.MatrixJoint28Part01
import Diameter.BuildGroup0127

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order28

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosedThrough50 : test Frame28.values 14 centers 0 50 = true := by
  have r0 : test Frame28.values 14 centers 0 29 = true := by
    have u0 : test Frame28.values 14 centers 0 17 = true := by decide +kernel
    have u17 : test Frame28.values 14 centers 17 7 = true := by decide +kernel
    have u24 : test Frame28.values 14 centers 24 5 = true := by decide +kernel
    have v24 : test Frame28.values 14 centers 0 24 = true :=
      join (a := 0) (b := 17) (c := 7) u0 u17
    have v29 : test Frame28.values 14 centers 0 29 = true :=
      join (a := 0) (b := 24) (c := 5) v24 u24
    exact v29
  have r29 : test Frame28.values 14 centers 29 12 = true := by
    have u29 : test Frame28.values 14 centers 29 4 = true := by decide +kernel
    have u33 : test Frame28.values 14 centers 33 4 = true := by decide +kernel
    have u37 : test Frame28.values 14 centers 37 4 = true := by decide +kernel
    have v8 : test Frame28.values 14 centers 29 8 = true :=
      join (a := 29) (b := 4) (c := 4) u29 u33
    have v12 : test Frame28.values 14 centers 29 12 = true :=
      join (a := 29) (b := 8) (c := 4) v8 u37
    exact v12
  have h41 : test Frame28.values 14 centers 0 41 = true :=
    join (a := 0) (b := 29) (c := 12) r0 r29
  have r41 : test Frame28.values 14 centers 41 9 = true := by
    have u41 : test Frame28.values 14 centers 41 3 = true := by decide +kernel
    have u44 : test Frame28.values 14 centers 44 3 = true := by decide +kernel
    have u47 : test Frame28.values 14 centers 47 3 = true := by decide +kernel
    have v6 : test Frame28.values 14 centers 41 6 = true :=
      join (a := 41) (b := 3) (c := 3) u41 u44
    have v9 : test Frame28.values 14 centers 41 9 = true :=
      join (a := 41) (b := 6) (c := 3) v6 u47
    exact v9
  have h50 : test Frame28.values 14 centers 0 50 = true :=
    join (a := 0) (b := 41) (c := 9) h41 r41
  exact h50

end Erdos1045.SecantMatrix.Joint.Order28
