module

public import Diameter.MatrixRoot62Input
import Diameter.MatrixRoot62Part0

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r58 : block 58 13 = true := by decide +kernel

private theorem r71 : block 71 11 = true := by decide +kernel

theorem part1 : block 58 24 = true := by
  have h24 : block 58 24 = true :=
    Fixed.scan_join (a := 58) (b := 13) (c := 11) r58 r71
  exact h24

end Erdos1045.SecantMatrix.Root62
