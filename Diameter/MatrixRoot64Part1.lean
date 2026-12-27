module

public import Diameter.MatrixRoot64Input
import Diameter.BuildAfterMatrixRoot64Part0

@[expose] public section

namespace Erdos1045.SecantMatrix.Root64

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r92 : block 92 9 = true := by decide +kernel

private theorem r101 : block 101 8 = true := by decide +kernel

private theorem r109 : block 109 7 = true := by decide +kernel

private theorem r116 : block 116 7 = true := by decide +kernel

private theorem r123 : block 123 5 = true := by decide +kernel

theorem part1 : block 92 36 = true := by
  have h17 : block 92 17 = true :=
    Fixed.scan_join (a := 92) (b := 9) (c := 8) r92 r101
  have h24 : block 92 24 = true :=
    Fixed.scan_join (a := 92) (b := 17) (c := 7) h17 r109
  have h31 : block 92 31 = true :=
    Fixed.scan_join (a := 92) (b := 24) (c := 7) h24 r116
  have h36 : block 92 36 = true :=
    Fixed.scan_join (a := 92) (b := 31) (c := 5) h31 r123
  exact h36

end Erdos1045.SecantMatrix.Root64
