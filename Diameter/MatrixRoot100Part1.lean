module

public import Diameter.MatrixRoot100Input
import Diameter.BuildGroup0229

@[expose] public section

namespace Erdos1045.SecantMatrix.Root100

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r101 : block 101 4 = true := by decide +kernel

private theorem r105 : block 105 4 = true := by decide +kernel

private theorem r109 : block 109 4 = true := by decide +kernel

private theorem r113 : block 113 4 = true := by decide +kernel

private theorem r117 : block 117 4 = true := by decide +kernel

private theorem r121 : block 121 3 = true := by decide +kernel

private theorem r124 : block 124 3 = true := by decide +kernel

private theorem r127 : block 127 3 = true := by decide +kernel

private theorem r130 : block 130 3 = true := by decide +kernel

private theorem r133 : block 133 3 = true := by decide +kernel

private theorem r136 : block 136 3 = true := by decide +kernel

private theorem r139 : block 139 3 = true := by decide +kernel

theorem part1 : block 101 41 = true := by
  have h8 : block 101 8 = true :=
    Fixed.scan_join (a := 101) (b := 4) (c := 4) r101 r105
  have h12 : block 101 12 = true :=
    Fixed.scan_join (a := 101) (b := 8) (c := 4) h8 r109
  have h16 : block 101 16 = true :=
    Fixed.scan_join (a := 101) (b := 12) (c := 4) h12 r113
  have h20 : block 101 20 = true :=
    Fixed.scan_join (a := 101) (b := 16) (c := 4) h16 r117
  have h23 : block 101 23 = true :=
    Fixed.scan_join (a := 101) (b := 20) (c := 3) h20 r121
  have h26 : block 101 26 = true :=
    Fixed.scan_join (a := 101) (b := 23) (c := 3) h23 r124
  have h29 : block 101 29 = true :=
    Fixed.scan_join (a := 101) (b := 26) (c := 3) h26 r127
  have h32 : block 101 32 = true :=
    Fixed.scan_join (a := 101) (b := 29) (c := 3) h29 r130
  have h35 : block 101 35 = true :=
    Fixed.scan_join (a := 101) (b := 32) (c := 3) h32 r133
  have h38 : block 101 38 = true :=
    Fixed.scan_join (a := 101) (b := 35) (c := 3) h35 r136
  have h41 : block 101 41 = true :=
    Fixed.scan_join (a := 101) (b := 38) (c := 3) h38 r139
  exact h41

end Erdos1045.SecantMatrix.Root100
