module

public import Diameter.MatrixRoot112Input
import Diameter.BuildGroup0181

@[expose] public section

namespace Erdos1045.SecantMatrix.Root112

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 12 = true := by decide +kernel

private theorem r12 : block 12 10 = true := by decide +kernel

private theorem r22 : block 22 8 = true := by decide +kernel

private theorem r30 : block 30 8 = true := by decide +kernel

private theorem r38 : block 38 6 = true := by decide +kernel

private theorem r44 : block 44 7 = true := by decide +kernel

private theorem r51 : block 51 6 = true := by decide +kernel

private theorem r57 : block 57 6 = true := by decide +kernel

private theorem r63 : block 63 5 = true := by decide +kernel

private theorem r68 : block 68 5 = true := by decide +kernel

private theorem r73 : block 73 5 = true := by decide +kernel

private theorem r78 : block 78 4 = true := by decide +kernel

private theorem r82 : block 82 4 = true := by decide +kernel

private theorem r86 : block 86 4 = true := by decide +kernel

private theorem r90 : block 90 4 = true := by decide +kernel

private theorem r94 : block 94 4 = true := by decide +kernel

private theorem r98 : block 98 4 = true := by decide +kernel

private theorem r102 : block 102 4 = true := by decide +kernel

private theorem r106 : block 106 3 = true := by decide +kernel

theorem part0 : block 0 109 = true := by
  have h22 : block 0 22 = true :=
    Fixed.scan_join (a := 0) (b := 12) (c := 10) r0 r12
  have h30 : block 0 30 = true :=
    Fixed.scan_join (a := 0) (b := 22) (c := 8) h22 r22
  have h38 : block 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 30) (c := 8) h30 r30
  have h44 : block 0 44 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 6) h38 r38
  have h51 : block 0 51 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 7) h44 r44
  have h57 : block 0 57 = true :=
    Fixed.scan_join (a := 0) (b := 51) (c := 6) h51 r51
  have h63 : block 0 63 = true :=
    Fixed.scan_join (a := 0) (b := 57) (c := 6) h57 r57
  have h68 : block 0 68 = true :=
    Fixed.scan_join (a := 0) (b := 63) (c := 5) h63 r63
  have h73 : block 0 73 = true :=
    Fixed.scan_join (a := 0) (b := 68) (c := 5) h68 r68
  have h78 : block 0 78 = true :=
    Fixed.scan_join (a := 0) (b := 73) (c := 5) h73 r73
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 78) (c := 4) h78 r78
  have h86 : block 0 86 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 4) h82 r82
  have h90 : block 0 90 = true :=
    Fixed.scan_join (a := 0) (b := 86) (c := 4) h86 r86
  have h94 : block 0 94 = true :=
    Fixed.scan_join (a := 0) (b := 90) (c := 4) h90 r90
  have h98 : block 0 98 = true :=
    Fixed.scan_join (a := 0) (b := 94) (c := 4) h94 r94
  have h102 : block 0 102 = true :=
    Fixed.scan_join (a := 0) (b := 98) (c := 4) h98 r98
  have h106 : block 0 106 = true :=
    Fixed.scan_join (a := 0) (b := 102) (c := 4) h102 r102
  have h109 : block 0 109 = true :=
    Fixed.scan_join (a := 0) (b := 106) (c := 3) h106 r106
  exact h109

end Erdos1045.SecantMatrix.Root112
