module

public import Diameter.MatrixRoot60Input
import Diameter.MatrixRoot60Part0
import Diameter.BuildAfterStationarySamples52Part01

@[expose] public section

namespace Erdos1045.SecantMatrix.Root60

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r82 : block 82 10 = true := by decide +kernel

private theorem r92 : block 92 9 = true := by decide +kernel

private theorem r101 : block 101 8 = true := by decide +kernel

private theorem r109 : block 109 7 = true := by decide +kernel

private theorem r116 : block 116 4 = true := by decide +kernel

theorem part1 : block 82 38 = true := by
  have h19 : block 82 19 = true :=
    Fixed.scan_join (a := 82) (b := 10) (c := 9) r82 r92
  have h27 : block 82 27 = true :=
    Fixed.scan_join (a := 82) (b := 19) (c := 8) h19 r101
  have h34 : block 82 34 = true :=
    Fixed.scan_join (a := 82) (b := 27) (c := 7) h27 r109
  have h38 : block 82 38 = true :=
    Fixed.scan_join (a := 82) (b := 34) (c := 4) h34 r116
  exact h38

end Erdos1045.SecantMatrix.Root60
