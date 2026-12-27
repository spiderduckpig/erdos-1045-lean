module

public import Diameter.MatrixRoot72Input
import Diameter.BuildGroup0317

@[expose] public section

namespace Erdos1045.SecantMatrix.Root72

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r101 : block 101 3 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 4 = true := by decide +kernel

private theorem r112 : block 112 4 = true := by decide +kernel

private theorem r116 : block 116 4 = true := by decide +kernel

private theorem r120 : block 120 4 = true := by decide +kernel

private theorem r124 : block 124 4 = true := by decide +kernel

private theorem r128 : block 128 4 = true := by decide +kernel

private theorem r132 : block 132 3 = true := by decide +kernel

private theorem r135 : block 135 3 = true := by decide +kernel

private theorem r138 : block 138 3 = true := by decide +kernel

private theorem r141 : block 141 3 = true := by decide +kernel

theorem part1 : block 101 43 = true := by
  have h7 : block 101 7 = true :=
    Fixed.scan_join (a := 101) (b := 3) (c := 4) r101 r104
  have h11 : block 101 11 = true :=
    Fixed.scan_join (a := 101) (b := 7) (c := 4) h7 r108
  have h15 : block 101 15 = true :=
    Fixed.scan_join (a := 101) (b := 11) (c := 4) h11 r112
  have h19 : block 101 19 = true :=
    Fixed.scan_join (a := 101) (b := 15) (c := 4) h15 r116
  have h23 : block 101 23 = true :=
    Fixed.scan_join (a := 101) (b := 19) (c := 4) h19 r120
  have h27 : block 101 27 = true :=
    Fixed.scan_join (a := 101) (b := 23) (c := 4) h23 r124
  have h31 : block 101 31 = true :=
    Fixed.scan_join (a := 101) (b := 27) (c := 4) h27 r128
  have h34 : block 101 34 = true :=
    Fixed.scan_join (a := 101) (b := 31) (c := 3) h31 r132
  have h37 : block 101 37 = true :=
    Fixed.scan_join (a := 101) (b := 34) (c := 3) h34 r135
  have h40 : block 101 40 = true :=
    Fixed.scan_join (a := 101) (b := 37) (c := 3) h37 r138
  have h43 : block 101 43 = true :=
    Fixed.scan_join (a := 101) (b := 40) (c := 3) h40 r141
  exact h43

end Erdos1045.SecantMatrix.Root72
