module

public import Diameter.MatrixJoint32Part04
import Diameter.BuildGroup0224

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order32

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosedThrough100 : test Frame32.values 16 centers 0 100 = true := by
  have h87 : test Frame32.values 16 centers 0 87 = true := enclosedThrough87
  have r87 : test Frame32.values 16 centers 87 5 = true := by
    have u87 : test Frame32.values 16 centers 87 2 = true := by decide +kernel
    have u89 : test Frame32.values 16 centers 89 2 = true := by decide +kernel
    have u91 : test Frame32.values 16 centers 91 1 = true := by decide +kernel
    have v4 : test Frame32.values 16 centers 87 4 = true :=
      join (a := 87) (b := 2) (c := 2) u87 u89
    have v5 : test Frame32.values 16 centers 87 5 = true :=
      join (a := 87) (b := 4) (c := 1) v4 u91
    exact v5
  have h92 : test Frame32.values 16 centers 0 92 = true :=
    join (a := 0) (b := 87) (c := 5) h87 r87
  have r92 : test Frame32.values 16 centers 92 4 = true := by
    have u92 : test Frame32.values 16 centers 92 2 = true := by decide +kernel
    have u94 : test Frame32.values 16 centers 94 2 = true := by decide +kernel
    have v4 : test Frame32.values 16 centers 92 4 = true :=
      join (a := 92) (b := 2) (c := 2) u92 u94
    exact v4
  have h96 : test Frame32.values 16 centers 0 96 = true :=
    join (a := 0) (b := 92) (c := 4) h92 r92
  have r96 : test Frame32.values 16 centers 96 4 = true := by
    have u96 : test Frame32.values 16 centers 96 2 = true := by decide +kernel
    have u98 : test Frame32.values 16 centers 98 2 = true := by decide +kernel
    have v4 : test Frame32.values 16 centers 96 4 = true :=
      join (a := 96) (b := 2) (c := 2) u96 u98
    exact v4
  have h100 : test Frame32.values 16 centers 0 100 = true :=
    join (a := 0) (b := 96) (c := 4) h96 r96
  exact h100

end Erdos1045.SecantMatrix.Joint.Order32
