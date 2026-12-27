module

public import Diameter.MatrixRoot64Input
import Diameter.BuildGroup0360

@[expose] public section

namespace Erdos1045.SecantMatrix.Root64

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 18 = true := by decide +kernel

private theorem r18 : block 18 12 = true := by decide +kernel

private theorem r30 : block 30 10 = true := by decide +kernel

private theorem r40 : block 40 9 = true := by decide +kernel

private theorem r49 : block 49 8 = true := by decide +kernel

private theorem r57 : block 57 7 = true := by decide +kernel

private theorem r64 : block 64 6 = true := by decide +kernel

private theorem r70 : block 70 6 = true := by decide +kernel

private theorem r76 : block 76 6 = true := by decide +kernel

private theorem r82 : block 82 5 = true := by decide +kernel

private theorem r87 : block 87 5 = true := by decide +kernel

theorem part0 : block 0 92 = true := by
  have h30 : block 0 30 = true :=
    Fixed.scan_join (a := 0) (b := 18) (c := 12) r0 r18
  have h40 : block 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 30) (c := 10) h30 r30
  have h49 : block 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 40) (c := 9) h40 r40
  have h57 : block 0 57 = true :=
    Fixed.scan_join (a := 0) (b := 49) (c := 8) h49 r49
  have h64 : block 0 64 = true :=
    Fixed.scan_join (a := 0) (b := 57) (c := 7) h57 r57
  have h70 : block 0 70 = true :=
    Fixed.scan_join (a := 0) (b := 64) (c := 6) h64 r64
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 70) (c := 6) h70 r70
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 6) h76 r76
  have h87 : block 0 87 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 5) h82 r82
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 87) (c := 5) h87 r87
  exact h92

end Erdos1045.SecantMatrix.Root64
