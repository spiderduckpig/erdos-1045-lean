module

public import Diameter.MatrixRoot62Mid
import Diameter.BuildAfterSecantFamily100

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r82 : block 82 10 = true := by decide +kernel

private theorem r92 : block 92 9 = true := by decide +kernel

theorem part2 : block 82 19 = true := by
  have h19 : block 82 19 = true :=
    Fixed.scan_join (a := 82) (b := 10) (c := 9) r82 r92
  exact h19

end Erdos1045.SecantMatrix.Root62
