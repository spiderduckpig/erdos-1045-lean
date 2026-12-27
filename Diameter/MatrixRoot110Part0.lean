module

public import Diameter.MatrixRoot110Input
import Diameter.BuildGroup0178

@[expose] public section

namespace Erdos1045.SecantMatrix.Root110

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

private theorem r62 : block 62 5 = true := by decide +kernel

private theorem r67 : block 67 5 = true := by decide +kernel

private theorem r72 : block 72 5 = true := by decide +kernel

private theorem r77 : block 77 5 = true := by decide +kernel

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
  have h50 : block 0 50 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 6) h44 r44
  have h56 : block 0 56 = true :=
    Fixed.scan_join (a := 0) (b := 50) (c := 6) h50 r50
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 56) (c := 6) h56 r56
  have h67 : block 0 67 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 5) h62 r62
  have h72 : block 0 72 = true :=
    Fixed.scan_join (a := 0) (b := 67) (c := 5) h67 r67
  have h77 : block 0 77 = true :=
    Fixed.scan_join (a := 0) (b := 72) (c := 5) h72 r72
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 77) (c := 5) h77 r77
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

end Erdos1045.SecantMatrix.Root110
