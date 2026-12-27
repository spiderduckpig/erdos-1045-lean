module

public import Diameter.MatrixRoot118Input
import Diameter.BuildGroup0179

@[expose] public section

namespace Erdos1045.SecantMatrix.Root118

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r158 : block 158 2 = true := by decide +kernel

private theorem r160 : block 160 2 = true := by decide +kernel

private theorem r162 : block 162 2 = true := by decide +kernel

private theorem r164 : block 164 2 = true := by decide +kernel

private theorem r166 : block 166 2 = true := by decide +kernel

theorem part1 : block 116 52 = true := by
  have h6 : block 116 6 = true :=
    Fixed.scan_join (a := 116) (b := 3) (c := 3) r116 r119
  have h9 : block 116 9 = true :=
    Fixed.scan_join (a := 116) (b := 6) (c := 3) h6 r122
  have h12 : block 116 12 = true :=
    Fixed.scan_join (a := 116) (b := 9) (c := 3) h9 r125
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
  have h44 : block 116 44 = true :=
    Fixed.scan_join (a := 116) (b := 42) (c := 2) h42 r158
  have h46 : block 116 46 = true :=
    Fixed.scan_join (a := 116) (b := 44) (c := 2) h44 r160
  have h48 : block 116 48 = true :=
    Fixed.scan_join (a := 116) (b := 46) (c := 2) h46 r162
  have h50 : block 116 50 = true :=
    Fixed.scan_join (a := 116) (b := 48) (c := 2) h48 r164
  have h52 : block 116 52 = true :=
    Fixed.scan_join (a := 116) (b := 50) (c := 2) h50 r166
  exact h52

end Erdos1045.SecantMatrix.Root118
