module

public import Diameter.MatrixJointCheck
public import Diameter.MatrixJointGram26
public import Diameter.MatrixFrame26
import Diameter.SecantBoxes26

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order26

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem prices : PairReady Frame26.values 13 := by decide +kernel

theorem symmetry : SymU 13 := by decide +kernel

theorem enclosed : test Frame26.values 13 centers 0 93 = true := by
  have r0 : test Frame26.values 13 centers 0 29 = true := by decide +kernel
  have r29 : test Frame26.values 13 centers 29 12 = true := by decide +kernel
  have h41 : test Frame26.values 13 centers 0 41 = true :=
    join (a := 0) (b := 29) (c := 12) r0 r29
  have r41 : test Frame26.values 13 centers 41 9 = true := by decide +kernel
  have h50 : test Frame26.values 13 centers 0 50 = true :=
    join (a := 0) (b := 41) (c := 9) h41 r41
  have r50 : test Frame26.values 13 centers 50 8 = true := by decide +kernel
  have h58 : test Frame26.values 13 centers 0 58 = true :=
    join (a := 0) (b := 50) (c := 8) h50 r50
  have r58 : test Frame26.values 13 centers 58 7 = true := by decide +kernel
  have h65 : test Frame26.values 13 centers 0 65 = true :=
    join (a := 0) (b := 58) (c := 7) h58 r58
  have r65 : test Frame26.values 13 centers 65 6 = true := by decide +kernel
  have h71 : test Frame26.values 13 centers 0 71 = true :=
    join (a := 0) (b := 65) (c := 6) h65 r65
  have r71 : test Frame26.values 13 centers 71 6 = true := by decide +kernel
  have h77 : test Frame26.values 13 centers 0 77 = true :=
    join (a := 0) (b := 71) (c := 6) h71 r71
  have r77 : test Frame26.values 13 centers 77 5 = true := by decide +kernel
  have h82 : test Frame26.values 13 centers 0 82 = true :=
    join (a := 0) (b := 77) (c := 5) h77 r77
  have r82 : test Frame26.values 13 centers 82 5 = true := by decide +kernel
  have h87 : test Frame26.values 13 centers 0 87 = true :=
    join (a := 0) (b := 82) (c := 5) h82 r82
  have r87 : test Frame26.values 13 centers 87 6 = true := by decide +kernel
  have h93 : test Frame26.values 13 centers 0 93 = true :=
    join (a := 0) (b := 87) (c := 6) h87 r87
  exact h93

theorem valid : Secant.Joint.Checked 13 :=
  checked_of_test (m := 13) (by decide) (by decide) Frame26.checked prices symmetry
    verified enclosed

end Erdos1045.SecantMatrix.Joint.Order26
