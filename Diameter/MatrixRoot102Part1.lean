module

public import Diameter.MatrixRoot102Input
import Diameter.BuildGroup0227

@[expose] public section

namespace Erdos1045.SecantMatrix.Root102

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r101 : block 101 3 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 4 = true := by decide +kernel

private theorem r112 : block 112 4 = true := by decide +kernel

private theorem r116 : block 116 4 = true := by decide +kernel

private theorem r120 : block 120 3 = true := by decide +kernel

private theorem r123 : block 123 3 = true := by decide +kernel

private theorem r126 : block 126 3 = true := by decide +kernel

private theorem r129 : block 129 3 = true := by decide +kernel

private theorem r132 : block 132 3 = true := by decide +kernel

private theorem r135 : block 135 3 = true := by decide +kernel

private theorem r138 : block 138 3 = true := by decide +kernel

private theorem r141 : block 141 3 = true := by decide +kernel

private theorem r144 : block 144 2 = true := by decide +kernel

private theorem r146 : block 146 2 = true := by decide +kernel

theorem part1 : block 101 47 = true := by
  have h7 : block 101 7 = true :=
    Fixed.scan_join (a := 101) (b := 3) (c := 4) r101 r104
  have h11 : block 101 11 = true :=
    Fixed.scan_join (a := 101) (b := 7) (c := 4) h7 r108
  have h15 : block 101 15 = true :=
    Fixed.scan_join (a := 101) (b := 11) (c := 4) h11 r112
  have h19 : block 101 19 = true :=
    Fixed.scan_join (a := 101) (b := 15) (c := 4) h15 r116
  have h22 : block 101 22 = true :=
    Fixed.scan_join (a := 101) (b := 19) (c := 3) h19 r120
  have h25 : block 101 25 = true :=
    Fixed.scan_join (a := 101) (b := 22) (c := 3) h22 r123
  have h28 : block 101 28 = true :=
    Fixed.scan_join (a := 101) (b := 25) (c := 3) h25 r126
  have h31 : block 101 31 = true :=
    Fixed.scan_join (a := 101) (b := 28) (c := 3) h28 r129
  have h34 : block 101 34 = true :=
    Fixed.scan_join (a := 101) (b := 31) (c := 3) h31 r132
  have h37 : block 101 37 = true :=
    Fixed.scan_join (a := 101) (b := 34) (c := 3) h34 r135
  have h40 : block 101 40 = true :=
    Fixed.scan_join (a := 101) (b := 37) (c := 3) h37 r138
  have h43 : block 101 43 = true :=
    Fixed.scan_join (a := 101) (b := 40) (c := 3) h40 r141
  have h45 : block 101 45 = true :=
    Fixed.scan_join (a := 101) (b := 43) (c := 2) h43 r144
  have h47 : block 101 47 = true :=
    Fixed.scan_join (a := 101) (b := 45) (c := 2) h45 r146
  exact h47

end Erdos1045.SecantMatrix.Root102
