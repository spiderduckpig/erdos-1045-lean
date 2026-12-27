module

public import Diameter.MatrixRoot62Mid

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r82 : block 82 5 = true := by decide +kernel

private theorem r87 : block 87 5 = true := by decide +kernel

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 5 = true := by decide +kernel

theorem part2 : block 82 19 = true := by
  have h10 : block 82 10 = true :=
    Fixed.scan_join (a := 82) (b := 5) (c := 5) r82 r87
  have h14 : block 82 14 = true :=
    Fixed.scan_join (a := 82) (b := 10) (c := 4) h10 r92
  have h19 : block 82 19 = true :=
    Fixed.scan_join (a := 82) (b := 14) (c := 5) h14 r96
  exact h19

end Erdos1045.SecantMatrix.Root62
