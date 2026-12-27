module

public import Diameter.MatrixRoot72Input
import Diameter.MatrixRoot72Part0
import Diameter.BuildAfterSmallCert10R31Group2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root72

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r101 : block 101 8 = true := by decide +kernel

private theorem r109 : block 109 7 = true := by decide +kernel

private theorem r116 : block 116 7 = true := by decide +kernel

private theorem r123 : block 123 7 = true := by decide +kernel

private theorem r130 : block 130 6 = true := by decide +kernel

private theorem r136 : block 136 6 = true := by decide +kernel

private theorem r142 : block 142 2 = true := by decide +kernel

theorem part1 : block 101 43 = true := by
  have h15 : block 101 15 = true :=
    Fixed.scan_join (a := 101) (b := 8) (c := 7) r101 r109
  have h22 : block 101 22 = true :=
    Fixed.scan_join (a := 101) (b := 15) (c := 7) h15 r116
  have h29 : block 101 29 = true :=
    Fixed.scan_join (a := 101) (b := 22) (c := 7) h22 r123
  have h35 : block 101 35 = true :=
    Fixed.scan_join (a := 101) (b := 29) (c := 6) h29 r130
  have h41 : block 101 41 = true :=
    Fixed.scan_join (a := 101) (b := 35) (c := 6) h35 r136
  have h43 : block 101 43 = true :=
    Fixed.scan_join (a := 101) (b := 41) (c := 2) h41 r142
  exact h43

end Erdos1045.SecantMatrix.Root72
