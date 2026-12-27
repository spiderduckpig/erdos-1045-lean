module

public import Diameter.MatrixRoot50Input
import Diameter.BuildAfterMatrixRoot112Gram

@[expose] public section

namespace Erdos1045.SecantMatrix.Root50

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 41 = true := by decide +kernel

private theorem r41 : block 41 17 = true := by decide +kernel

private theorem r58 : block 58 13 = true := by decide +kernel

theorem part0 : block 0 71 = true := by
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 41) (c := 17) r0 r41
  have h71 : block 0 71 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 13) h58 r58
  exact h71

end Erdos1045.SecantMatrix.Root50
