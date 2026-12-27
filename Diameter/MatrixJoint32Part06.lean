module

public import Diameter.MatrixJoint32Part05

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order32

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosedThrough112 : test Frame32.values 16 centers 0 112 = true := by
  have h100 : test Frame32.values 16 centers 0 100 = true := enclosedThrough100
  have r100 : test Frame32.values 16 centers 100 4 = true := by
    have u100 : test Frame32.values 16 centers 100 1 = true := by decide +kernel
    have u101 : test Frame32.values 16 centers 101 1 = true := by decide +kernel
    have u102 : test Frame32.values 16 centers 102 1 = true := by decide +kernel
    have u103 : test Frame32.values 16 centers 103 1 = true := by decide +kernel
    have v2 : test Frame32.values 16 centers 100 2 = true :=
      join (a := 100) (b := 1) (c := 1) u100 u101
    have v3 : test Frame32.values 16 centers 100 3 = true :=
      join (a := 100) (b := 2) (c := 1) v2 u102
    have v4 : test Frame32.values 16 centers 100 4 = true :=
      join (a := 100) (b := 3) (c := 1) v3 u103
    exact v4
  have h104 : test Frame32.values 16 centers 0 104 = true :=
    join (a := 0) (b := 100) (c := 4) h100 r100
  have r104 : test Frame32.values 16 centers 104 4 = true := by
    have u104 : test Frame32.values 16 centers 104 1 = true := by decide +kernel
    have u105 : test Frame32.values 16 centers 105 1 = true := by decide +kernel
    have u106 : test Frame32.values 16 centers 106 1 = true := by decide +kernel
    have u107 : test Frame32.values 16 centers 107 1 = true := by decide +kernel
    have v2 : test Frame32.values 16 centers 104 2 = true :=
      join (a := 104) (b := 1) (c := 1) u104 u105
    have v3 : test Frame32.values 16 centers 104 3 = true :=
      join (a := 104) (b := 2) (c := 1) v2 u106
    have v4 : test Frame32.values 16 centers 104 4 = true :=
      join (a := 104) (b := 3) (c := 1) v3 u107
    exact v4
  have h108 : test Frame32.values 16 centers 0 108 = true :=
    join (a := 0) (b := 104) (c := 4) h104 r104
  have r108 : test Frame32.values 16 centers 108 4 = true := by
    have u108 : test Frame32.values 16 centers 108 1 = true := by decide +kernel
    have u109 : test Frame32.values 16 centers 109 1 = true := by decide +kernel
    have u110 : test Frame32.values 16 centers 110 1 = true := by decide +kernel
    have u111 : test Frame32.values 16 centers 111 1 = true := by decide +kernel
    have v2 : test Frame32.values 16 centers 108 2 = true :=
      join (a := 108) (b := 1) (c := 1) u108 u109
    have v3 : test Frame32.values 16 centers 108 3 = true :=
      join (a := 108) (b := 2) (c := 1) v2 u110
    have v4 : test Frame32.values 16 centers 108 4 = true :=
      join (a := 108) (b := 3) (c := 1) v3 u111
    exact v4
  have h112 : test Frame32.values 16 centers 0 112 = true :=
    join (a := 0) (b := 108) (c := 4) h108 r108
  exact h112

end Erdos1045.SecantMatrix.Joint.Order32
