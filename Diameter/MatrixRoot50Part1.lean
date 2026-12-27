module

public import Diameter.MatrixRoot50Input
import Diameter.MatrixRoot50Part0

@[expose] public section

namespace Erdos1045.SecantMatrix.Root50

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r71 : block 71 11 = true := by decide +kernel

private theorem r82 : block 82 10 = true := by decide +kernel

private theorem r92 : block 92 8 = true := by decide +kernel

theorem part1 : block 71 29 = true := by
  have h21 : block 71 21 = true :=
    Fixed.scan_join (a := 71) (b := 11) (c := 10) r71 r82
  have h29 : block 71 29 = true :=
    Fixed.scan_join (a := 71) (b := 21) (c := 8) h21 r92
  exact h29

end Erdos1045.SecantMatrix.Root50
