module

public import Diameter.MatrixRoot64Input
import Diameter.BuildAfterSmallCert10R26Group2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root64

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 41 = true := by decide +kernel

private theorem r41 : block 41 17 = true := by decide +kernel

private theorem r58 : block 58 13 = true := by decide +kernel

private theorem r71 : block 71 11 = true := by decide +kernel

private theorem r82 : block 82 10 = true := by decide +kernel

theorem part0 : block 0 92 = true := by
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 41) (c := 17) r0 r41
  have h71 : block 0 71 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 13) h58 r58
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 71) (c := 11) h71 r71
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 10) h82 r82
  exact h92

end Erdos1045.SecantMatrix.Root64
