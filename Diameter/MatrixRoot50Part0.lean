module

public import Diameter.MatrixRoot50Input

@[expose] public section

namespace Erdos1045.SecantMatrix.Root50

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 20 = true := by decide +kernel

private theorem r20 : block 20 12 = true := by decide +kernel

private theorem r32 : block 32 10 = true := by decide +kernel

private theorem r42 : block 42 8 = true := by decide +kernel

private theorem r50 : block 50 8 = true := by decide +kernel

private theorem r58 : block 58 6 = true := by decide +kernel

private theorem r64 : block 64 7 = true := by decide +kernel

theorem part0 : block 0 71 = true := by
  have h32 : block 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 12) r0 r20
  have h42 : block 0 42 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 10) h32 r32
  have h50 : block 0 50 = true :=
    Fixed.scan_join (a := 0) (b := 42) (c := 8) h42 r42
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 50) (c := 8) h50 r50
  have h64 : block 0 64 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 6) h58 r58
  have h71 : block 0 71 = true :=
    Fixed.scan_join (a := 0) (b := 64) (c := 7) h64 r64
  exact h71

end Erdos1045.SecantMatrix.Root50
