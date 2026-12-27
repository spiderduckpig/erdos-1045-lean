module

public import Diameter.MatrixRoot76Input
import Diameter.BuildGroup0321

@[expose] public section

namespace Erdos1045.SecantMatrix.Root76

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 14 = true := by decide +kernel

private theorem r14 : block 14 12 = true := by decide +kernel

private theorem r26 : block 26 10 = true := by decide +kernel

private theorem r36 : block 36 8 = true := by decide +kernel

private theorem r44 : block 44 8 = true := by decide +kernel

private theorem r52 : block 52 6 = true := by decide +kernel

private theorem r58 : block 58 6 = true := by decide +kernel

private theorem r64 : block 64 6 = true := by decide +kernel

private theorem r70 : block 70 6 = true := by decide +kernel

private theorem r76 : block 76 5 = true := by decide +kernel

private theorem r81 : block 81 5 = true := by decide +kernel

private theorem r86 : block 86 5 = true := by decide +kernel

private theorem r91 : block 91 5 = true := by decide +kernel

private theorem r96 : block 96 5 = true := by decide +kernel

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
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 52) (c := 6) h52 r52
  have h64 : block 0 64 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 6) h58 r58
  have h70 : block 0 70 = true :=
    Fixed.scan_join (a := 0) (b := 64) (c := 6) h64 r64
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 70) (c := 6) h70 r70
  have h81 : block 0 81 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 5) h76 r76
  have h86 : block 0 86 = true :=
    Fixed.scan_join (a := 0) (b := 81) (c := 5) h81 r81
  have h91 : block 0 91 = true :=
    Fixed.scan_join (a := 0) (b := 86) (c := 5) h86 r86
  have h96 : block 0 96 = true :=
    Fixed.scan_join (a := 0) (b := 91) (c := 5) h91 r91
  have h101 : block 0 101 = true :=
    Fixed.scan_join (a := 0) (b := 96) (c := 5) h96 r96
  have h105 : block 0 105 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 4) h101 r101
  have h109 : block 0 109 = true :=
    Fixed.scan_join (a := 0) (b := 105) (c := 4) h105 r105
  exact h109

end Erdos1045.SecantMatrix.Root76
