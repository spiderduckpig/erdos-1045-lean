module

public import Diameter.MatrixRoot78Input
import Diameter.BuildAfterSmallCert10R30Group2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root78

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r109 : block 109 7 = true := by decide +kernel

private theorem r116 : block 116 7 = true := by decide +kernel

private theorem r123 : block 123 7 = true := by decide +kernel

private theorem r130 : block 130 6 = true := by decide +kernel

private theorem r136 : block 136 6 = true := by decide +kernel

private theorem r142 : block 142 6 = true := by decide +kernel

private theorem r148 : block 148 5 = true := by decide +kernel

private theorem r153 : block 153 3 = true := by decide +kernel

theorem part1 : block 109 47 = true := by
  have h14 : block 109 14 = true :=
    Fixed.scan_join (a := 109) (b := 7) (c := 7) r109 r116
  have h21 : block 109 21 = true :=
    Fixed.scan_join (a := 109) (b := 14) (c := 7) h14 r123
  have h27 : block 109 27 = true :=
    Fixed.scan_join (a := 109) (b := 21) (c := 6) h21 r130
  have h33 : block 109 33 = true :=
    Fixed.scan_join (a := 109) (b := 27) (c := 6) h27 r136
  have h39 : block 109 39 = true :=
    Fixed.scan_join (a := 109) (b := 33) (c := 6) h33 r142
  have h44 : block 109 44 = true :=
    Fixed.scan_join (a := 109) (b := 39) (c := 5) h39 r148
  have h47 : block 109 47 = true :=
    Fixed.scan_join (a := 109) (b := 44) (c := 3) h44 r153
  exact h47

end Erdos1045.SecantMatrix.Root78
