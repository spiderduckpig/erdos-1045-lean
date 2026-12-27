module

public import Diameter.MatrixRoot98Input
import Diameter.BuildAfterMatrixLoser20Group9

@[expose] public section

namespace Erdos1045.SecantMatrix.Root98

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 41 = true := by decide +kernel

private theorem r41 : block 41 17 = true := by decide +kernel

private theorem r58 : block 58 13 = true := by decide +kernel

private theorem r71 : block 71 11 = true := by decide +kernel

private theorem r82 : block 82 10 = true := by decide +kernel

private theorem r92 : block 92 9 = true := by decide +kernel

private theorem r101 : block 101 8 = true := by decide +kernel

private theorem r109 : block 109 7 = true := by decide +kernel

private theorem r116 : block 116 7 = true := by decide +kernel

private theorem r123 : block 123 7 = true := by decide +kernel

private theorem r130 : block 130 6 = true := by decide +kernel

private theorem r136 : block 136 6 = true := by decide +kernel

theorem part0 : block 0 142 = true := by
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 41) (c := 17) r0 r41
  have h71 : block 0 71 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 13) h58 r58
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 71) (c := 11) h71 r71
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 10) h82 r82
  have h101 : block 0 101 = true :=
    Fixed.scan_join (a := 0) (b := 92) (c := 9) h92 r92
  have h109 : block 0 109 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 8) h101 r101
  have h116 : block 0 116 = true :=
    Fixed.scan_join (a := 0) (b := 109) (c := 7) h109 r109
  have h123 : block 0 123 = true :=
    Fixed.scan_join (a := 0) (b := 116) (c := 7) h116 r116
  have h130 : block 0 130 = true :=
    Fixed.scan_join (a := 0) (b := 123) (c := 7) h123 r123
  have h136 : block 0 136 = true :=
    Fixed.scan_join (a := 0) (b := 130) (c := 6) h130 r130
  have h142 : block 0 142 = true :=
    Fixed.scan_join (a := 0) (b := 136) (c := 6) h136 r136
  exact h142

end Erdos1045.SecantMatrix.Root98
