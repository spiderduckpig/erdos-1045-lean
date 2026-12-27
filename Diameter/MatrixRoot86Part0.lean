module

public import Diameter.MatrixRoot86Input
import Diameter.BuildGroup0249

@[expose] public section

namespace Erdos1045.SecantMatrix.Root86

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 14 = true := by decide +kernel

private theorem r14 : block 14 10 = true := by decide +kernel

private theorem r24 : block 24 8 = true := by decide +kernel

private theorem r32 : block 32 8 = true := by decide +kernel

private theorem r40 : block 40 8 = true := by decide +kernel

private theorem r48 : block 48 6 = true := by decide +kernel

private theorem r54 : block 54 6 = true := by decide +kernel

private theorem r60 : block 60 6 = true := by decide +kernel

private theorem r66 : block 66 6 = true := by decide +kernel

private theorem r72 : block 72 5 = true := by decide +kernel

private theorem r77 : block 77 5 = true := by decide +kernel

private theorem r82 : block 82 5 = true := by decide +kernel

private theorem r87 : block 87 5 = true := by decide +kernel

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 4 = true := by decide +kernel

private theorem r100 : block 100 4 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 4 = true := by decide +kernel

private theorem r112 : block 112 4 = true := by decide +kernel

private theorem r116 : block 116 4 = true := by decide +kernel

private theorem r120 : block 120 3 = true := by decide +kernel

theorem part0 : block 0 123 = true := by
  have h24 : block 0 24 = true :=
    Fixed.scan_join (a := 0) (b := 14) (c := 10) r0 r14
  have h32 : block 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 24) (c := 8) h24 r24
  have h40 : block 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 8) h32 r32
  have h48 : block 0 48 = true :=
    Fixed.scan_join (a := 0) (b := 40) (c := 8) h40 r40
  have h54 : block 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 48) (c := 6) h48 r48
  have h60 : block 0 60 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 6) h54 r54
  have h66 : block 0 66 = true :=
    Fixed.scan_join (a := 0) (b := 60) (c := 6) h60 r60
  have h72 : block 0 72 = true :=
    Fixed.scan_join (a := 0) (b := 66) (c := 6) h66 r66
  have h77 : block 0 77 = true :=
    Fixed.scan_join (a := 0) (b := 72) (c := 5) h72 r72
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 77) (c := 5) h77 r77
  have h87 : block 0 87 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 5) h82 r82
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 87) (c := 5) h87 r87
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
  have h123 : block 0 123 = true :=
    Fixed.scan_join (a := 0) (b := 120) (c := 3) h120 r120
  exact h123

end Erdos1045.SecantMatrix.Root86
