module

public import Diameter.MatrixRoot90Input
import Diameter.BuildGroup0233

@[expose] public section

namespace Erdos1045.SecantMatrix.Root90

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 14 = true := by decide +kernel

private theorem r14 : block 14 11 = true := by decide +kernel

private theorem r25 : block 25 9 = true := by decide +kernel

private theorem r34 : block 34 8 = true := by decide +kernel

private theorem r42 : block 42 7 = true := by decide +kernel

private theorem r49 : block 49 7 = true := by decide +kernel

private theorem r56 : block 56 6 = true := by decide +kernel

private theorem r62 : block 62 6 = true := by decide +kernel

private theorem r68 : block 68 5 = true := by decide +kernel

private theorem r73 : block 73 5 = true := by decide +kernel

private theorem r78 : block 78 5 = true := by decide +kernel

private theorem r83 : block 83 5 = true := by decide +kernel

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
  have h25 : block 0 25 = true :=
    Fixed.scan_join (a := 0) (b := 14) (c := 11) r0 r14
  have h34 : block 0 34 = true :=
    Fixed.scan_join (a := 0) (b := 25) (c := 9) h25 r25
  have h42 : block 0 42 = true :=
    Fixed.scan_join (a := 0) (b := 34) (c := 8) h34 r34
  have h49 : block 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 42) (c := 7) h42 r42
  have h56 : block 0 56 = true :=
    Fixed.scan_join (a := 0) (b := 49) (c := 7) h49 r49
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 56) (c := 6) h56 r56
  have h68 : block 0 68 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 6) h62 r62
  have h73 : block 0 73 = true :=
    Fixed.scan_join (a := 0) (b := 68) (c := 5) h68 r68
  have h78 : block 0 78 = true :=
    Fixed.scan_join (a := 0) (b := 73) (c := 5) h73 r73
  have h83 : block 0 83 = true :=
    Fixed.scan_join (a := 0) (b := 78) (c := 5) h78 r78
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 83) (c := 5) h83 r83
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

end Erdos1045.SecantMatrix.Root90
