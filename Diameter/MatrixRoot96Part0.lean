module

public import Diameter.MatrixRoot96Input
import Diameter.BuildGroup0224

@[expose] public section

namespace Erdos1045.SecantMatrix.Root96

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 12 = true := by decide +kernel

private theorem r12 : block 12 10 = true := by decide +kernel

private theorem r22 : block 22 8 = true := by decide +kernel

private theorem r30 : block 30 8 = true := by decide +kernel

private theorem r38 : block 38 6 = true := by decide +kernel

private theorem r44 : block 44 6 = true := by decide +kernel

private theorem r50 : block 50 6 = true := by decide +kernel

private theorem r56 : block 56 6 = true := by decide +kernel

private theorem r62 : block 62 6 = true := by decide +kernel

private theorem r68 : block 68 5 = true := by decide +kernel

private theorem r73 : block 73 5 = true := by decide +kernel

private theorem r78 : block 78 5 = true := by decide +kernel

private theorem r83 : block 83 5 = true := by decide +kernel

private theorem r88 : block 88 5 = true := by decide +kernel

private theorem r93 : block 93 4 = true := by decide +kernel

private theorem r97 : block 97 4 = true := by decide +kernel

private theorem r101 : block 101 4 = true := by decide +kernel

private theorem r105 : block 105 4 = true := by decide +kernel

private theorem r109 : block 109 4 = true := by decide +kernel

private theorem r113 : block 113 4 = true := by decide +kernel

private theorem r117 : block 117 4 = true := by decide +kernel

private theorem r121 : block 121 3 = true := by decide +kernel

private theorem r124 : block 124 3 = true := by decide +kernel

private theorem r127 : block 127 3 = true := by decide +kernel

private theorem r130 : block 130 3 = true := by decide +kernel

private theorem r133 : block 133 3 = true := by decide +kernel

theorem part0 : block 0 136 = true := by
  have h22 : block 0 22 = true :=
    Fixed.scan_join (a := 0) (b := 12) (c := 10) r0 r12
  have h30 : block 0 30 = true :=
    Fixed.scan_join (a := 0) (b := 22) (c := 8) h22 r22
  have h38 : block 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 30) (c := 8) h30 r30
  have h44 : block 0 44 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 6) h38 r38
  have h50 : block 0 50 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 6) h44 r44
  have h56 : block 0 56 = true :=
    Fixed.scan_join (a := 0) (b := 50) (c := 6) h50 r50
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
  have h93 : block 0 93 = true :=
    Fixed.scan_join (a := 0) (b := 88) (c := 5) h88 r88
  have h97 : block 0 97 = true :=
    Fixed.scan_join (a := 0) (b := 93) (c := 4) h93 r93
  have h101 : block 0 101 = true :=
    Fixed.scan_join (a := 0) (b := 97) (c := 4) h97 r97
  have h105 : block 0 105 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 4) h101 r101
  have h109 : block 0 109 = true :=
    Fixed.scan_join (a := 0) (b := 105) (c := 4) h105 r105
  have h113 : block 0 113 = true :=
    Fixed.scan_join (a := 0) (b := 109) (c := 4) h109 r109
  have h117 : block 0 117 = true :=
    Fixed.scan_join (a := 0) (b := 113) (c := 4) h113 r113
  have h121 : block 0 121 = true :=
    Fixed.scan_join (a := 0) (b := 117) (c := 4) h117 r117
  have h124 : block 0 124 = true :=
    Fixed.scan_join (a := 0) (b := 121) (c := 3) h121 r121
  have h127 : block 0 127 = true :=
    Fixed.scan_join (a := 0) (b := 124) (c := 3) h124 r124
  have h130 : block 0 130 = true :=
    Fixed.scan_join (a := 0) (b := 127) (c := 3) h127 r127
  have h133 : block 0 133 = true :=
    Fixed.scan_join (a := 0) (b := 130) (c := 3) h130 r130
  have h136 : block 0 136 = true :=
    Fixed.scan_join (a := 0) (b := 133) (c := 3) h133 r133
  exact h136

end Erdos1045.SecantMatrix.Root96
