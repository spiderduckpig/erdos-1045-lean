module

public import Diameter.MatrixRoot106Input
import Diameter.BuildGroup0210

@[expose] public section

namespace Erdos1045.SecantMatrix.Root106

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r109 : block 109 4 = true := by decide +kernel

private theorem r113 : block 113 4 = true := by decide +kernel

private theorem r117 : block 117 3 = true := by decide +kernel

private theorem r120 : block 120 3 = true := by decide +kernel

private theorem r123 : block 123 3 = true := by decide +kernel

private theorem r126 : block 126 3 = true := by decide +kernel

private theorem r129 : block 129 3 = true := by decide +kernel

private theorem r132 : block 132 3 = true := by decide +kernel

private theorem r135 : block 135 3 = true := by decide +kernel

private theorem r138 : block 138 3 = true := by decide +kernel

private theorem r141 : block 141 3 = true := by decide +kernel

private theorem r144 : block 144 3 = true := by decide +kernel

private theorem r147 : block 147 3 = true := by decide +kernel

private theorem r150 : block 150 3 = true := by decide +kernel

theorem part1 : block 109 44 = true := by
  have h8 : block 109 8 = true :=
    Fixed.scan_join (a := 109) (b := 4) (c := 4) r109 r113
  have h11 : block 109 11 = true :=
    Fixed.scan_join (a := 109) (b := 8) (c := 3) h8 r117
  have h14 : block 109 14 = true :=
    Fixed.scan_join (a := 109) (b := 11) (c := 3) h11 r120
  have h17 : block 109 17 = true :=
    Fixed.scan_join (a := 109) (b := 14) (c := 3) h14 r123
  have h20 : block 109 20 = true :=
    Fixed.scan_join (a := 109) (b := 17) (c := 3) h17 r126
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
  exact h44

end Erdos1045.SecantMatrix.Root106
