module

public import Diameter.MatrixRoot62Input
import Diameter.BuildGroup0305

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r58 : block 58 6 = true := by decide +kernel

private theorem r64 : block 64 6 = true := by decide +kernel

private theorem r70 : block 70 6 = true := by decide +kernel

private theorem r76 : block 76 6 = true := by decide +kernel

theorem part1 : block 58 24 = true := by
  have h12 : block 58 12 = true :=
    Fixed.scan_join (a := 58) (b := 6) (c := 6) r58 r64
  have h18 : block 58 18 = true :=
    Fixed.scan_join (a := 58) (b := 12) (c := 6) h12 r70
  have h24 : block 58 24 = true :=
    Fixed.scan_join (a := 58) (b := 18) (c := 6) h18 r76
  exact h24

end Erdos1045.SecantMatrix.Root62
