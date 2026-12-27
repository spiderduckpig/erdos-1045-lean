module

public import Diameter.MatrixRoot50Input
import Diameter.BuildGroup0349

@[expose] public section

namespace Erdos1045.SecantMatrix.Root50

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r71 : block 71 5 = true := by decide +kernel

private theorem r76 : block 76 6 = true := by decide +kernel

private theorem r82 : block 82 6 = true := by decide +kernel

private theorem r88 : block 88 4 = true := by decide +kernel

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 4 = true := by decide +kernel

theorem part1 : block 71 29 = true := by
  have h11 : block 71 11 = true :=
    Fixed.scan_join (a := 71) (b := 5) (c := 6) r71 r76
  have h17 : block 71 17 = true :=
    Fixed.scan_join (a := 71) (b := 11) (c := 6) h11 r82
  have h21 : block 71 21 = true :=
    Fixed.scan_join (a := 71) (b := 17) (c := 4) h17 r88
  have h25 : block 71 25 = true :=
    Fixed.scan_join (a := 71) (b := 21) (c := 4) h21 r92
  have h29 : block 71 29 = true :=
    Fixed.scan_join (a := 71) (b := 25) (c := 4) h25 r96
  exact h29

end Erdos1045.SecantMatrix.Root50
