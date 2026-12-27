module

public import Diameter.MatrixRoot70Input
import Diameter.BuildAfterSmallCert10R3

@[expose] public section

namespace Erdos1045.SecantMatrix.Root70

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r101 : block 101 8 = true := by decide +kernel

private theorem r109 : block 109 7 = true := by decide +kernel

private theorem r116 : block 116 7 = true := by decide +kernel

private theorem r123 : block 123 7 = true := by decide +kernel

private theorem r130 : block 130 6 = true := by decide +kernel

private theorem r136 : block 136 4 = true := by decide +kernel

theorem part1 : block 101 39 = true := by
  have h15 : block 101 15 = true :=
    Fixed.scan_join (a := 101) (b := 8) (c := 7) r101 r109
  have h22 : block 101 22 = true :=
    Fixed.scan_join (a := 101) (b := 15) (c := 7) h15 r116
  have h29 : block 101 29 = true :=
    Fixed.scan_join (a := 101) (b := 22) (c := 7) h22 r123
  have h35 : block 101 35 = true :=
    Fixed.scan_join (a := 101) (b := 29) (c := 6) h29 r130
  have h39 : block 101 39 = true :=
    Fixed.scan_join (a := 101) (b := 35) (c := 4) h35 r136
  exact h39

end Erdos1045.SecantMatrix.Root70
