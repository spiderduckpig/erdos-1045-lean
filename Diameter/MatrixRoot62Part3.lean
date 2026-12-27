module

public import Diameter.MatrixRoot62Mid
import Diameter.MatrixRoot62Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r101 : block 101 8 = true := by decide +kernel

private theorem r109 : block 109 7 = true := by decide +kernel

private theorem r116 : block 116 8 = true := by decide +kernel

theorem part3 : block 101 23 = true := by
  have h15 : block 101 15 = true :=
    Fixed.scan_join (a := 101) (b := 8) (c := 7) r101 r109
  have h23 : block 101 23 = true :=
    Fixed.scan_join (a := 101) (b := 15) (c := 8) h15 r116
  exact h23

end Erdos1045.SecantMatrix.Root62
