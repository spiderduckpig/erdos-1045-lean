module

public import Diameter.MatrixRoot118Input
import Diameter.MatrixRoot118Part0

@[expose] public section

namespace Erdos1045.SecantMatrix.Root118

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r116 : block 116 7 = true := by decide +kernel

private theorem r123 : block 123 7 = true := by decide +kernel

private theorem r130 : block 130 6 = true := by decide +kernel

private theorem r136 : block 136 6 = true := by decide +kernel

private theorem r142 : block 142 6 = true := by decide +kernel

private theorem r148 : block 148 5 = true := by decide +kernel

private theorem r153 : block 153 5 = true := by decide +kernel

private theorem r158 : block 158 5 = true := by decide +kernel

private theorem r163 : block 163 5 = true := by decide +kernel

theorem part1 : block 116 52 = true := by
  have h14 : block 116 14 = true :=
    Fixed.scan_join (a := 116) (b := 7) (c := 7) r116 r123
  have h20 : block 116 20 = true :=
    Fixed.scan_join (a := 116) (b := 14) (c := 6) h14 r130
  have h26 : block 116 26 = true :=
    Fixed.scan_join (a := 116) (b := 20) (c := 6) h20 r136
  have h32 : block 116 32 = true :=
    Fixed.scan_join (a := 116) (b := 26) (c := 6) h26 r142
  have h37 : block 116 37 = true :=
    Fixed.scan_join (a := 116) (b := 32) (c := 5) h32 r148
  have h42 : block 116 42 = true :=
    Fixed.scan_join (a := 116) (b := 37) (c := 5) h37 r153
  have h47 : block 116 47 = true :=
    Fixed.scan_join (a := 116) (b := 42) (c := 5) h42 r158
  have h52 : block 116 52 = true :=
    Fixed.scan_join (a := 116) (b := 47) (c := 5) h47 r163
  exact h52

end Erdos1045.SecantMatrix.Root118
