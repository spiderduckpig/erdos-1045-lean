module

public import Diameter.MatrixRoot78Input
import Diameter.BuildGroup0281

@[expose] public section

namespace Erdos1045.SecantMatrix.Root78

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r109 : block 109 4 = true := by decide +kernel

private theorem r113 : block 113 4 = true := by decide +kernel

private theorem r117 : block 117 4 = true := by decide +kernel

private theorem r121 : block 121 4 = true := by decide +kernel

private theorem r125 : block 125 4 = true := by decide +kernel

private theorem r129 : block 129 3 = true := by decide +kernel

private theorem r132 : block 132 3 = true := by decide +kernel

private theorem r135 : block 135 3 = true := by decide +kernel

private theorem r138 : block 138 3 = true := by decide +kernel

private theorem r141 : block 141 3 = true := by decide +kernel

private theorem r144 : block 144 3 = true := by decide +kernel

private theorem r147 : block 147 3 = true := by decide +kernel

private theorem r150 : block 150 3 = true := by decide +kernel

private theorem r153 : block 153 3 = true := by decide +kernel

theorem part1 : block 109 47 = true := by
  have h8 : block 109 8 = true :=
    Fixed.scan_join (a := 109) (b := 4) (c := 4) r109 r113
  have h12 : block 109 12 = true :=
    Fixed.scan_join (a := 109) (b := 8) (c := 4) h8 r117
  have h16 : block 109 16 = true :=
    Fixed.scan_join (a := 109) (b := 12) (c := 4) h12 r121
  have h20 : block 109 20 = true :=
    Fixed.scan_join (a := 109) (b := 16) (c := 4) h16 r125
  have h23 : block 109 23 = true :=
    Fixed.scan_join (a := 109) (b := 20) (c := 3) h20 r129
  have h26 : block 109 26 = true :=
    Fixed.scan_join (a := 109) (b := 23) (c := 3) h23 r132
  have h29 : block 109 29 = true :=
    Fixed.scan_join (a := 109) (b := 26) (c := 3) h26 r135
  have h32 : block 109 32 = true :=
    Fixed.scan_join (a := 109) (b := 29) (c := 3) h29 r138
  have h35 : block 109 35 = true :=
    Fixed.scan_join (a := 109) (b := 32) (c := 3) h32 r141
  have h38 : block 109 38 = true :=
    Fixed.scan_join (a := 109) (b := 35) (c := 3) h35 r144
  have h41 : block 109 41 = true :=
    Fixed.scan_join (a := 109) (b := 38) (c := 3) h38 r147
  have h44 : block 109 44 = true :=
    Fixed.scan_join (a := 109) (b := 41) (c := 3) h41 r150
  have h47 : block 109 47 = true :=
    Fixed.scan_join (a := 109) (b := 44) (c := 3) h44 r153
  exact h47

end Erdos1045.SecantMatrix.Root78
