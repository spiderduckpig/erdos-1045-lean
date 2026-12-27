module

public import Diameter.MatrixRoot58Input

@[expose] public section

namespace Erdos1045.SecantMatrix.Root58

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 18 = true := by decide +kernel

private theorem r18 : block 18 12 = true := by decide +kernel

private theorem r30 : block 30 10 = true := by decide +kernel

private theorem r40 : block 40 8 = true := by decide +kernel

private theorem r48 : block 48 8 = true := by decide +kernel

private theorem r56 : block 56 7 = true := by decide +kernel

private theorem r63 : block 63 7 = true := by decide +kernel

private theorem r70 : block 70 6 = true := by decide +kernel

private theorem r76 : block 76 6 = true := by decide +kernel

theorem part0 : block 0 82 = true := by
  have h30 : block 0 30 = true :=
    Fixed.scan_join (a := 0) (b := 18) (c := 12) r0 r18
  have h40 : block 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 30) (c := 10) h30 r30
  have h48 : block 0 48 = true :=
    Fixed.scan_join (a := 0) (b := 40) (c := 8) h40 r40
  have h56 : block 0 56 = true :=
    Fixed.scan_join (a := 0) (b := 48) (c := 8) h48 r48
  have h63 : block 0 63 = true :=
    Fixed.scan_join (a := 0) (b := 56) (c := 7) h56 r56
  have h70 : block 0 70 = true :=
    Fixed.scan_join (a := 0) (b := 63) (c := 7) h63 r63
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 70) (c := 6) h70 r70
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 6) h76 r76
  exact h82

end Erdos1045.SecantMatrix.Root58
