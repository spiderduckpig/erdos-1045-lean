module

public import Diameter.MatrixRoot92Input
import Diameter.BuildGroup0237

@[expose] public section

namespace Erdos1045.SecantMatrix.Root92

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 12 = true := by decide +kernel

private theorem r12 : block 12 10 = true := by decide +kernel

private theorem r22 : block 22 8 = true := by decide +kernel

private theorem r30 : block 30 8 = true := by decide +kernel

private theorem r38 : block 38 8 = true := by decide +kernel

private theorem r46 : block 46 6 = true := by decide +kernel

private theorem r52 : block 52 6 = true := by decide +kernel

private theorem r58 : block 58 6 = true := by decide +kernel

private theorem r64 : block 64 6 = true := by decide +kernel

private theorem r70 : block 70 5 = true := by decide +kernel

private theorem r75 : block 75 5 = true := by decide +kernel

private theorem r80 : block 80 4 = true := by decide +kernel

private theorem r84 : block 84 4 = true := by decide +kernel

private theorem r88 : block 88 4 = true := by decide +kernel

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 4 = true := by decide +kernel

private theorem r100 : block 100 4 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 4 = true := by decide +kernel

private theorem r112 : block 112 4 = true := by decide +kernel

private theorem r116 : block 116 4 = true := by decide +kernel

private theorem r120 : block 120 4 = true := by decide +kernel

private theorem r124 : block 124 3 = true := by decide +kernel

private theorem r127 : block 127 3 = true := by decide +kernel

theorem part0 : block 0 130 = true := by
  have h22 : block 0 22 = true :=
    Fixed.scan_join (a := 0) (b := 12) (c := 10) r0 r12
  have h30 : block 0 30 = true :=
    Fixed.scan_join (a := 0) (b := 22) (c := 8) h22 r22
  have h38 : block 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 30) (c := 8) h30 r30
  have h46 : block 0 46 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 8) h38 r38
  have h52 : block 0 52 = true :=
    Fixed.scan_join (a := 0) (b := 46) (c := 6) h46 r46
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 52) (c := 6) h52 r52
  have h64 : block 0 64 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 6) h58 r58
  have h70 : block 0 70 = true :=
    Fixed.scan_join (a := 0) (b := 64) (c := 6) h64 r64
  have h75 : block 0 75 = true :=
    Fixed.scan_join (a := 0) (b := 70) (c := 5) h70 r70
  have h80 : block 0 80 = true :=
    Fixed.scan_join (a := 0) (b := 75) (c := 5) h75 r75
  have h84 : block 0 84 = true :=
    Fixed.scan_join (a := 0) (b := 80) (c := 4) h80 r80
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 84) (c := 4) h84 r84
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 88) (c := 4) h88 r88
  have h96 : block 0 96 = true :=
    Fixed.scan_join (a := 0) (b := 92) (c := 4) h92 r92
  have h100 : block 0 100 = true :=
    Fixed.scan_join (a := 0) (b := 96) (c := 4) h96 r96
  have h104 : block 0 104 = true :=
    Fixed.scan_join (a := 0) (b := 100) (c := 4) h100 r100
  have h108 : block 0 108 = true :=
    Fixed.scan_join (a := 0) (b := 104) (c := 4) h104 r104
  have h112 : block 0 112 = true :=
    Fixed.scan_join (a := 0) (b := 108) (c := 4) h108 r108
  have h116 : block 0 116 = true :=
    Fixed.scan_join (a := 0) (b := 112) (c := 4) h112 r112
  have h120 : block 0 120 = true :=
    Fixed.scan_join (a := 0) (b := 116) (c := 4) h116 r116
  have h124 : block 0 124 = true :=
    Fixed.scan_join (a := 0) (b := 120) (c := 4) h120 r120
  have h127 : block 0 127 = true :=
    Fixed.scan_join (a := 0) (b := 124) (c := 3) h124 r124
  have h130 : block 0 130 = true :=
    Fixed.scan_join (a := 0) (b := 127) (c := 3) h127 r127
  exact h130

end Erdos1045.SecantMatrix.Root92
