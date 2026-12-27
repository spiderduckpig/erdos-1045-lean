module

public import Diameter.MatrixRoot82Input
import Diameter.BuildGroup0277

@[expose] public section

namespace Erdos1045.SecantMatrix.Root82

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r116 : block 116 4 = true := by decide +kernel

private theorem r120 : block 120 4 = true := by decide +kernel

private theorem r124 : block 124 4 = true := by decide +kernel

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

private theorem r158 : block 158 3 = true := by decide +kernel

private theorem r161 : block 161 3 = true := by decide +kernel

theorem part1 : block 116 48 = true := by
  have h8 : block 116 8 = true :=
    Fixed.scan_join (a := 116) (b := 4) (c := 4) r116 r120
  have h12 : block 116 12 = true :=
    Fixed.scan_join (a := 116) (b := 8) (c := 4) h8 r124
  have h15 : block 116 15 = true :=
    Fixed.scan_join (a := 116) (b := 12) (c := 3) h12 r128
  have h18 : block 116 18 = true :=
    Fixed.scan_join (a := 116) (b := 15) (c := 3) h15 r131
  have h21 : block 116 21 = true :=
    Fixed.scan_join (a := 116) (b := 18) (c := 3) h18 r134
  have h24 : block 116 24 = true :=
    Fixed.scan_join (a := 116) (b := 21) (c := 3) h21 r137
  have h27 : block 116 27 = true :=
    Fixed.scan_join (a := 116) (b := 24) (c := 3) h24 r140
  have h30 : block 116 30 = true :=
    Fixed.scan_join (a := 116) (b := 27) (c := 3) h27 r143
  have h33 : block 116 33 = true :=
    Fixed.scan_join (a := 116) (b := 30) (c := 3) h30 r146
  have h36 : block 116 36 = true :=
    Fixed.scan_join (a := 116) (b := 33) (c := 3) h33 r149
  have h39 : block 116 39 = true :=
    Fixed.scan_join (a := 116) (b := 36) (c := 3) h36 r152
  have h42 : block 116 42 = true :=
    Fixed.scan_join (a := 116) (b := 39) (c := 3) h39 r155
  have h45 : block 116 45 = true :=
    Fixed.scan_join (a := 116) (b := 42) (c := 3) h42 r158
  have h48 : block 116 48 = true :=
    Fixed.scan_join (a := 116) (b := 45) (c := 3) h45 r161
  exact h48

end Erdos1045.SecantMatrix.Root82
