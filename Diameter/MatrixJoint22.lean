module

public import Diameter.MatrixJointCheck
public import Diameter.MatrixJointGram22
public import Diameter.MatrixFrame22
import Diameter.SecantBoxes22

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order22

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem prices : PairReady Frame22.values 11 := by decide +kernel

theorem symmetry : SymU 11 := by decide +kernel

theorem enclosed : test Frame22.values 11 centers 0 79 = true := by
  have r0 : test Frame22.values 11 centers 0 29 = true := by decide +kernel
  have r29 : test Frame22.values 11 centers 29 12 = true := by decide +kernel
  have h41 : test Frame22.values 11 centers 0 41 = true :=
    join (a := 0) (b := 29) (c := 12) r0 r29
  have r41 : test Frame22.values 11 centers 41 9 = true := by decide +kernel
  have h50 : test Frame22.values 11 centers 0 50 = true :=
    join (a := 0) (b := 41) (c := 9) h41 r41
  have r50 : test Frame22.values 11 centers 50 8 = true := by decide +kernel
  have h58 : test Frame22.values 11 centers 0 58 = true :=
    join (a := 0) (b := 50) (c := 8) h50 r50
  have r58 : test Frame22.values 11 centers 58 7 = true := by decide +kernel
  have h65 : test Frame22.values 11 centers 0 65 = true :=
    join (a := 0) (b := 58) (c := 7) h58 r58
  have r65 : test Frame22.values 11 centers 65 6 = true := by decide +kernel
  have h71 : test Frame22.values 11 centers 0 71 = true :=
    join (a := 0) (b := 65) (c := 6) h65 r65
  have r71 : test Frame22.values 11 centers 71 6 = true := by decide +kernel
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
