module

public import Diameter.MatrixJointCheck
public import Diameter.MatrixJointGram32
public import Diameter.MatrixFrame32
import Diameter.SecantBoxes32

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order32

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem prices : PairReady Frame32.values 16 := by decide +kernel

theorem symmetry : SymU 16 := by decide +kernel

theorem enclosed : test Frame32.values 16 centers 0 114 = true := by
  have r0 : test Frame32.values 16 centers 0 29 = true := by decide +kernel
  have r29 : test Frame32.values 16 centers 29 12 = true := by decide +kernel
  have h41 : test Frame32.values 16 centers 0 41 = true :=
    join (a := 0) (b := 29) (c := 12) r0 r29
  have r41 : test Frame32.values 16 centers 41 9 = true := by decide +kernel
  have h50 : test Frame32.values 16 centers 0 50 = true :=
    join (a := 0) (b := 41) (c := 9) h41 r41
  have r50 : test Frame32.values 16 centers 50 8 = true := by decide +kernel
  have h58 : test Frame32.values 16 centers 0 58 = true :=
    join (a := 0) (b := 50) (c := 8) h50 r50
  have r58 : test Frame32.values 16 centers 58 7 = true := by decide +kernel
  have h65 : test Frame32.values 16 centers 0 65 = true :=
    join (a := 0) (b := 58) (c := 7) h58 r58
  have r65 : test Frame32.values 16 centers 65 6 = true := by decide +kernel
  have h71 : test Frame32.values 16 centers 0 71 = true :=
    join (a := 0) (b := 65) (c := 6) h65 r65
  have r71 : test Frame32.values 16 centers 71 6 = true := by decide +kernel
  have h77 : test Frame32.values 16 centers 0 77 = true :=
    join (a := 0) (b := 71) (c := 6) h71 r71
  have r77 : test Frame32.values 16 centers 77 5 = true := by decide +kernel
  have h82 : test Frame32.values 16 centers 0 82 = true :=
    join (a := 0) (b := 77) (c := 5) h77 r77
  have r82 : test Frame32.values 16 centers 82 5 = true := by decide +kernel
  have h87 : test Frame32.values 16 centers 0 87 = true :=
    join (a := 0) (b := 82) (c := 5) h82 r82
  have r87 : test Frame32.values 16 centers 87 5 = true := by decide +kernel
  have h92 : test Frame32.values 16 centers 0 92 = true :=
    join (a := 0) (b := 87) (c := 5) h87 r87
  have r92 : test Frame32.values 16 centers 92 4 = true := by decide +kernel
  have h96 : test Frame32.values 16 centers 0 96 = true :=
    join (a := 0) (b := 92) (c := 4) h92 r92
  have r96 : test Frame32.values 16 centers 96 4 = true := by decide +kernel
  have h100 : test Frame32.values 16 centers 0 100 = true :=
    join (a := 0) (b := 96) (c := 4) h96 r96
  have r100 : test Frame32.values 16 centers 100 4 = true := by decide +kernel
  have h104 : test Frame32.values 16 centers 0 104 = true :=
    join (a := 0) (b := 100) (c := 4) h100 r100
  have r104 : test Frame32.values 16 centers 104 4 = true := by decide +kernel
  have h108 : test Frame32.values 16 centers 0 108 = true :=
    join (a := 0) (b := 104) (c := 4) h104 r104
  have r108 : test Frame32.values 16 centers 108 4 = true := by decide +kernel
  have h112 : test Frame32.values 16 centers 0 112 = true :=
    join (a := 0) (b := 108) (c := 4) h108 r108
  have r112 : test Frame32.values 16 centers 112 2 = true := by decide +kernel
  have h114 : test Frame32.values 16 centers 0 114 = true :=
    join (a := 0) (b := 112) (c := 2) h112 r112
  exact h114

theorem valid : Secant.Joint.Checked 16 :=
  checked_of_test (m := 16) (by decide) (by decide) Frame32.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order32
