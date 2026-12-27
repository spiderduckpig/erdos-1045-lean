module

public import Diameter.MatrixRoot74Input

@[expose] public section

namespace Erdos1045.SecantMatrix.Root74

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

private theorem r128 : block 128 3 = true := by decide +kernel

private theorem r131 : block 131 3 = true := by decide +kernel

private theorem r134 : block 134 3 = true := by decide +kernel

private theorem r137 : block 137 3 = true := by decide +kernel

private theorem r140 : block 140 3 = true := by decide +kernel

private theorem r143 : block 143 3 = true := by decide +kernel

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
  have h23 : block 101 23 = true :=
    Fixed.scan_join (a := 101) (b := 19) (c := 4) h19 r120
  have h27 : block 101 27 = true :=
    Fixed.scan_join (a := 101) (b := 23) (c := 4) h23 r124
  have h30 : block 101 30 = true :=
    Fixed.scan_join (a := 101) (b := 27) (c := 3) h27 r128
  have h33 : block 101 33 = true :=
    Fixed.scan_join (a := 101) (b := 30) (c := 3) h30 r131
  have h36 : block 101 36 = true :=
    Fixed.scan_join (a := 101) (b := 33) (c := 3) h33 r134
  have h39 : block 101 39 = true :=
    Fixed.scan_join (a := 101) (b := 36) (c := 3) h36 r137
  have h42 : block 101 42 = true :=
    Fixed.scan_join (a := 101) (b := 39) (c := 3) h39 r140
  have h45 : block 101 45 = true :=
    Fixed.scan_join (a := 101) (b := 42) (c := 3) h42 r143
  have h47 : block 101 47 = true :=
    Fixed.scan_join (a := 101) (b := 45) (c := 2) h45 r146
  exact h47

end Erdos1045.SecantMatrix.Root74
