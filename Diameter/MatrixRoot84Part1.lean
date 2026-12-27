module

public import Diameter.MatrixRoot84Input
import Diameter.BuildGroup0308

@[expose] public section

namespace Erdos1045.SecantMatrix.Root84

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r116 : block 116 4 = true := by decide +kernel

private theorem r120 : block 120 4 = true := by decide +kernel

private theorem r124 : block 124 3 = true := by decide +kernel

private theorem r127 : block 127 3 = true := by decide +kernel

private theorem r130 : block 130 3 = true := by decide +kernel

private theorem r133 : block 133 3 = true := by decide +kernel

private theorem r136 : block 136 3 = true := by decide +kernel

private theorem r139 : block 139 3 = true := by decide +kernel

private theorem r142 : block 142 3 = true := by decide +kernel

private theorem r145 : block 145 3 = true := by decide +kernel

private theorem r148 : block 148 3 = true := by decide +kernel

private theorem r151 : block 151 3 = true := by decide +kernel

private theorem r154 : block 154 3 = true := by decide +kernel

private theorem r157 : block 157 3 = true := by decide +kernel

private theorem r160 : block 160 3 = true := by decide +kernel

private theorem r163 : block 163 3 = true := by decide +kernel

private theorem r166 : block 166 2 = true := by decide +kernel

theorem part1 : block 116 52 = true := by
  have h8 : block 116 8 = true :=
    Fixed.scan_join (a := 116) (b := 4) (c := 4) r116 r120
  have h11 : block 116 11 = true :=
    Fixed.scan_join (a := 116) (b := 8) (c := 3) h8 r124
  have h14 : block 116 14 = true :=
    Fixed.scan_join (a := 116) (b := 11) (c := 3) h11 r127
  have h17 : block 116 17 = true :=
    Fixed.scan_join (a := 116) (b := 14) (c := 3) h14 r130
  have h20 : block 116 20 = true :=
    Fixed.scan_join (a := 116) (b := 17) (c := 3) h17 r133
  have h23 : block 116 23 = true :=
    Fixed.scan_join (a := 116) (b := 20) (c := 3) h20 r136
  have h26 : block 116 26 = true :=
    Fixed.scan_join (a := 116) (b := 23) (c := 3) h23 r139
  have h29 : block 116 29 = true :=
    Fixed.scan_join (a := 116) (b := 26) (c := 3) h26 r142
  have h32 : block 116 32 = true :=
    Fixed.scan_join (a := 116) (b := 29) (c := 3) h29 r145
  have h35 : block 116 35 = true :=
    Fixed.scan_join (a := 116) (b := 32) (c := 3) h32 r148
  have h38 : block 116 38 = true :=
    Fixed.scan_join (a := 116) (b := 35) (c := 3) h35 r151
  have h41 : block 116 41 = true :=
    Fixed.scan_join (a := 116) (b := 38) (c := 3) h38 r154
  have h44 : block 116 44 = true :=
    Fixed.scan_join (a := 116) (b := 41) (c := 3) h41 r157
  have h47 : block 116 47 = true :=
    Fixed.scan_join (a := 116) (b := 44) (c := 3) h44 r160
  have h50 : block 116 50 = true :=
    Fixed.scan_join (a := 116) (b := 47) (c := 3) h47 r163
  have h52 : block 116 52 = true :=
    Fixed.scan_join (a := 116) (b := 50) (c := 2) h50 r166
  exact h52

end Erdos1045.SecantMatrix.Root84
