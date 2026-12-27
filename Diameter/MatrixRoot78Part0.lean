module

public import Diameter.MatrixRoot78Input
import Diameter.BuildGroup0309

@[expose] public section

namespace Erdos1045.SecantMatrix.Root78

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 14 = true := by decide +kernel

private theorem r14 : block 14 12 = true := by decide +kernel

private theorem r26 : block 26 10 = true := by decide +kernel

private theorem r36 : block 36 8 = true := by decide +kernel

private theorem r44 : block 44 8 = true := by decide +kernel

private theorem r52 : block 52 7 = true := by decide +kernel

private theorem r59 : block 59 6 = true := by decide +kernel

private theorem r65 : block 65 6 = true := by decide +kernel

private theorem r71 : block 71 6 = true := by decide +kernel

private theorem r77 : block 77 5 = true := by decide +kernel

private theorem r82 : block 82 5 = true := by decide +kernel

private theorem r87 : block 87 5 = true := by decide +kernel

private theorem r92 : block 92 5 = true := by decide +kernel

private theorem r97 : block 97 4 = true := by decide +kernel

private theorem r101 : block 101 4 = true := by decide +kernel

private theorem r105 : block 105 4 = true := by decide +kernel

theorem part0 : block 0 109 = true := by
  have h26 : block 0 26 = true :=
    Fixed.scan_join (a := 0) (b := 14) (c := 12) r0 r14
  have h36 : block 0 36 = true :=
    Fixed.scan_join (a := 0) (b := 26) (c := 10) h26 r26
  have h44 : block 0 44 = true :=
    Fixed.scan_join (a := 0) (b := 36) (c := 8) h36 r36
  have h52 : block 0 52 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 8) h44 r44
  have h59 : block 0 59 = true :=
    Fixed.scan_join (a := 0) (b := 52) (c := 7) h52 r52
  have h65 : block 0 65 = true :=
    Fixed.scan_join (a := 0) (b := 59) (c := 6) h59 r59
  have h71 : block 0 71 = true :=
    Fixed.scan_join (a := 0) (b := 65) (c := 6) h65 r65
  have h77 : block 0 77 = true :=
    Fixed.scan_join (a := 0) (b := 71) (c := 6) h71 r71
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 77) (c := 5) h77 r77
  have h87 : block 0 87 = true :=
    Fixed.scan_join (a := 0) (b := 82) (c := 5) h82 r82
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 87) (c := 5) h87 r87
  have h97 : block 0 97 = true :=
    Fixed.scan_join (a := 0) (b := 92) (c := 5) h92 r92
  have h101 : block 0 101 = true :=
    Fixed.scan_join (a := 0) (b := 97) (c := 4) h97 r97
  have h105 : block 0 105 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 4) h101 r101
  have h109 : block 0 109 = true :=
    Fixed.scan_join (a := 0) (b := 105) (c := 4) h105 r105
  exact h109

end Erdos1045.SecantMatrix.Root78
