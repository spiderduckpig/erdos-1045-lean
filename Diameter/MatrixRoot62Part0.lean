module

public import Diameter.MatrixRoot62Input

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 16 = true := by decide +kernel

private theorem r16 : block 16 10 = true := by decide +kernel

private theorem r26 : block 26 10 = true := by decide +kernel

private theorem r36 : block 36 8 = true := by decide +kernel

private theorem r44 : block 44 8 = true := by decide +kernel

private theorem r52 : block 52 6 = true := by decide +kernel

theorem part0 : block 0 58 = true := by
  have h26 : block 0 26 = true :=
    Fixed.scan_join (a := 0) (b := 16) (c := 10) r0 r16
  have h36 : block 0 36 = true :=
    Fixed.scan_join (a := 0) (b := 26) (c := 10) h26 r26
  have h44 : block 0 44 = true :=
    Fixed.scan_join (a := 0) (b := 36) (c := 8) h36 r36
  have h52 : block 0 52 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 8) h44 r44
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 52) (c := 6) h52 r52
  exact h58

end Erdos1045.SecantMatrix.Root62
