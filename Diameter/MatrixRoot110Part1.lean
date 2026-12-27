module

public import Diameter.MatrixRoot110Input
import Diameter.BuildGroup0192

@[expose] public section

namespace Erdos1045.SecantMatrix.Root110

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r109 : block 109 3 = true := by decide +kernel

private theorem r112 : block 112 4 = true := by decide +kernel

private theorem r116 : block 116 3 = true := by decide +kernel

private theorem r119 : block 119 3 = true := by decide +kernel

private theorem r122 : block 122 3 = true := by decide +kernel

private theorem r125 : block 125 3 = true := by decide +kernel

private theorem r128 : block 128 3 = true := by decide +kernel

private theorem r131 : block 131 3 = true := by decide +kernel

private theorem r134 : block 134 3 = true := by decide +kernel

private theorem r137 : block 137 3 = true := by decide +kernel

private theorem r140 : block 140 3 = true := by decide +kernel

private theorem r143 : block 143 3 = true := by decide +kernel

private theorem r146 : block 146 3 = true := by decide +kernel

private theorem r149 : block 149 3 = true := by decide +kernel

private theorem r152 : block 152 3 = true := by decide +kernel

private theorem r155 : block 155 3 = true := by decide +kernel

theorem part1 : block 109 49 = true := by
  have h7 : block 109 7 = true :=
    Fixed.scan_join (a := 109) (b := 3) (c := 4) r109 r112
  have h10 : block 109 10 = true :=
    Fixed.scan_join (a := 109) (b := 7) (c := 3) h7 r116
  have h13 : block 109 13 = true :=
    Fixed.scan_join (a := 109) (b := 10) (c := 3) h10 r119
  have h16 : block 109 16 = true :=
    Fixed.scan_join (a := 109) (b := 13) (c := 3) h13 r122
  have h19 : block 109 19 = true :=
    Fixed.scan_join (a := 109) (b := 16) (c := 3) h16 r125
  have h22 : block 109 22 = true :=
    Fixed.scan_join (a := 109) (b := 19) (c := 3) h19 r128
  have h25 : block 109 25 = true :=
    Fixed.scan_join (a := 109) (b := 22) (c := 3) h22 r131
  have h28 : block 109 28 = true :=
    Fixed.scan_join (a := 109) (b := 25) (c := 3) h25 r134
  have h31 : block 109 31 = true :=
    Fixed.scan_join (a := 109) (b := 28) (c := 3) h28 r137
  have h34 : block 109 34 = true :=
    Fixed.scan_join (a := 109) (b := 31) (c := 3) h31 r140
  have h37 : block 109 37 = true :=
    Fixed.scan_join (a := 109) (b := 34) (c := 3) h34 r143
  have h40 : block 109 40 = true :=
    Fixed.scan_join (a := 109) (b := 37) (c := 3) h37 r146
  have h43 : block 109 43 = true :=
    Fixed.scan_join (a := 109) (b := 40) (c := 3) h40 r149
  have h46 : block 109 46 = true :=
    Fixed.scan_join (a := 109) (b := 43) (c := 3) h43 r152
  have h49 : block 109 49 = true :=
    Fixed.scan_join (a := 109) (b := 46) (c := 3) h46 r155
  exact h49

end Erdos1045.SecantMatrix.Root110
