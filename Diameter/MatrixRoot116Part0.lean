module

public import Diameter.MatrixRoot116Input
import Diameter.BuildGroup0161

@[expose] public section

namespace Erdos1045.SecantMatrix.Root116

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 10 = true := by decide +kernel

private theorem r10 : block 10 10 = true := by decide +kernel

private theorem r20 : block 20 8 = true := by decide +kernel

private theorem r28 : block 28 8 = true := by decide +kernel

private theorem r36 : block 36 6 = true := by decide +kernel

private theorem r42 : block 42 7 = true := by decide +kernel

private theorem r49 : block 49 6 = true := by decide +kernel

private theorem r55 : block 55 6 = true := by decide +kernel

private theorem r61 : block 61 5 = true := by decide +kernel

private theorem r66 : block 66 5 = true := by decide +kernel

private theorem r71 : block 71 5 = true := by decide +kernel

private theorem r76 : block 76 4 = true := by decide +kernel

private theorem r80 : block 80 5 = true := by decide +kernel

private theorem r85 : block 85 4 = true := by decide +kernel

private theorem r89 : block 89 4 = true := by decide +kernel

private theorem r93 : block 93 4 = true := by decide +kernel

private theorem r97 : block 97 4 = true := by decide +kernel

private theorem r101 : block 101 4 = true := by decide +kernel

private theorem r105 : block 105 4 = true := by decide +kernel

private theorem r109 : block 109 4 = true := by decide +kernel

private theorem r113 : block 113 3 = true := by decide +kernel

theorem part0 : block 0 116 = true := by
  have h20 : block 0 20 = true :=
    Fixed.scan_join (a := 0) (b := 10) (c := 10) r0 r10
  have h28 : block 0 28 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 8) h20 r20
  have h36 : block 0 36 = true :=
    Fixed.scan_join (a := 0) (b := 28) (c := 8) h28 r28
  have h42 : block 0 42 = true :=
    Fixed.scan_join (a := 0) (b := 36) (c := 6) h36 r36
  have h49 : block 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 42) (c := 7) h42 r42
  have h55 : block 0 55 = true :=
    Fixed.scan_join (a := 0) (b := 49) (c := 6) h49 r49
  have h61 : block 0 61 = true :=
    Fixed.scan_join (a := 0) (b := 55) (c := 6) h55 r55
  have h66 : block 0 66 = true :=
    Fixed.scan_join (a := 0) (b := 61) (c := 5) h61 r61
  have h71 : block 0 71 = true :=
    Fixed.scan_join (a := 0) (b := 66) (c := 5) h66 r66
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 71) (c := 5) h71 r71
  have h80 : block 0 80 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 4) h76 r76
  have h85 : block 0 85 = true :=
    Fixed.scan_join (a := 0) (b := 80) (c := 5) h80 r80
  have h89 : block 0 89 = true :=
    Fixed.scan_join (a := 0) (b := 85) (c := 4) h85 r85
  have h93 : block 0 93 = true :=
    Fixed.scan_join (a := 0) (b := 89) (c := 4) h89 r89
  have h97 : block 0 97 = true :=
    Fixed.scan_join (a := 0) (b := 93) (c := 4) h93 r93
  have h101 : block 0 101 = true :=
    Fixed.scan_join (a := 0) (b := 97) (c := 4) h97 r97
  have h105 : block 0 105 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 4) h101 r101
  have h109 : block 0 109 = true :=
    Fixed.scan_join (a := 0) (b := 105) (c := 4) h105 r105
  have h113 : block 0 113 = true :=
    Fixed.scan_join (a := 0) (b := 109) (c := 4) h109 r109
  have h116 : block 0 116 = true :=
    Fixed.scan_join (a := 0) (b := 113) (c := 3) h113 r113
  exact h116

end Erdos1045.SecantMatrix.Root116
