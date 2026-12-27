module

public import Diameter.MatrixRoot72Input
import Diameter.BuildGroup0322

@[expose] public section

namespace Erdos1045.SecantMatrix.Root72

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 16 = true := by decide +kernel

private theorem r16 : block 16 12 = true := by decide +kernel

private theorem r28 : block 28 10 = true := by decide +kernel

private theorem r38 : block 38 8 = true := by decide +kernel

private theorem r46 : block 46 8 = true := by decide +kernel

private theorem r54 : block 54 6 = true := by decide +kernel

private theorem r60 : block 60 6 = true := by decide +kernel

private theorem r66 : block 66 6 = true := by decide +kernel

private theorem r72 : block 72 6 = true := by decide +kernel

private theorem r78 : block 78 5 = true := by decide +kernel

private theorem r83 : block 83 5 = true := by decide +kernel

private theorem r88 : block 88 4 = true := by decide +kernel

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 5 = true := by decide +kernel

theorem part0 : block 0 101 = true := by
  have h28 : block 0 28 = true :=
    Fixed.scan_join (a := 0) (b := 16) (c := 12) r0 r16
  have h38 : block 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 28) (c := 10) h28 r28
  have h46 : block 0 46 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 8) h38 r38
  have h54 : block 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 46) (c := 8) h46 r46
  have h60 : block 0 60 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 6) h54 r54
  have h66 : block 0 66 = true :=
    Fixed.scan_join (a := 0) (b := 60) (c := 6) h60 r60
  have h72 : block 0 72 = true :=
    Fixed.scan_join (a := 0) (b := 66) (c := 6) h66 r66
  have h78 : block 0 78 = true :=
    Fixed.scan_join (a := 0) (b := 72) (c := 6) h72 r72
  have h83 : block 0 83 = true :=
    Fixed.scan_join (a := 0) (b := 78) (c := 5) h78 r78
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 83) (c := 5) h83 r83
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 88) (c := 4) h88 r88
  have h96 : block 0 96 = true :=
    Fixed.scan_join (a := 0) (b := 92) (c := 4) h92 r92
  have h101 : block 0 101 = true :=
    Fixed.scan_join (a := 0) (b := 96) (c := 5) h96 r96
  exact h101

end Erdos1045.SecantMatrix.Root72
