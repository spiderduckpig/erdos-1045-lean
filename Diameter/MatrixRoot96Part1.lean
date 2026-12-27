module

public import Diameter.MatrixRoot96Input
import Diameter.BuildGroup0245

@[expose] public section

namespace Erdos1045.SecantMatrix.Root96

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r168 : block 168 2 = true := by decide +kernel

private theorem r170 : block 170 2 = true := by decide +kernel

private theorem r172 : block 172 2 = true := by decide +kernel

private theorem r174 : block 174 2 = true := by decide +kernel

private theorem r176 : block 176 2 = true := by decide +kernel

private theorem r178 : block 178 2 = true := by decide +kernel

private theorem r180 : block 180 2 = true := by decide +kernel

private theorem r182 : block 182 2 = true := by decide +kernel

private theorem r184 : block 184 2 = true := by decide +kernel

private theorem r186 : block 186 2 = true := by decide +kernel

private theorem r188 : block 188 2 = true := by decide +kernel

private theorem r190 : block 190 2 = true := by decide +kernel

theorem part1 : block 136 56 = true := by
  have h6 : block 136 6 = true :=
    Fixed.scan_join (a := 136) (b := 3) (c := 3) r136 r139
  have h9 : block 136 9 = true :=
    Fixed.scan_join (a := 136) (b := 6) (c := 3) h6 r142
  have h12 : block 136 12 = true :=
    Fixed.scan_join (a := 136) (b := 9) (c := 3) h9 r145
  have h15 : block 136 15 = true :=
    Fixed.scan_join (a := 136) (b := 12) (c := 3) h12 r148
  have h18 : block 136 18 = true :=
    Fixed.scan_join (a := 136) (b := 15) (c := 3) h15 r151
  have h21 : block 136 21 = true :=
    Fixed.scan_join (a := 136) (b := 18) (c := 3) h18 r154
  have h24 : block 136 24 = true :=
    Fixed.scan_join (a := 136) (b := 21) (c := 3) h21 r157
  have h27 : block 136 27 = true :=
    Fixed.scan_join (a := 136) (b := 24) (c := 3) h24 r160
  have h30 : block 136 30 = true :=
    Fixed.scan_join (a := 136) (b := 27) (c := 3) h27 r163
  have h32 : block 136 32 = true :=
    Fixed.scan_join (a := 136) (b := 30) (c := 2) h30 r166
  have h34 : block 136 34 = true :=
    Fixed.scan_join (a := 136) (b := 32) (c := 2) h32 r168
  have h36 : block 136 36 = true :=
    Fixed.scan_join (a := 136) (b := 34) (c := 2) h34 r170
  have h38 : block 136 38 = true :=
    Fixed.scan_join (a := 136) (b := 36) (c := 2) h36 r172
  have h40 : block 136 40 = true :=
    Fixed.scan_join (a := 136) (b := 38) (c := 2) h38 r174
  have h42 : block 136 42 = true :=
    Fixed.scan_join (a := 136) (b := 40) (c := 2) h40 r176
  have h44 : block 136 44 = true :=
    Fixed.scan_join (a := 136) (b := 42) (c := 2) h42 r178
  have h46 : block 136 46 = true :=
    Fixed.scan_join (a := 136) (b := 44) (c := 2) h44 r180
  have h48 : block 136 48 = true :=
    Fixed.scan_join (a := 136) (b := 46) (c := 2) h46 r182
  have h50 : block 136 50 = true :=
    Fixed.scan_join (a := 136) (b := 48) (c := 2) h48 r184
  have h52 : block 136 52 = true :=
    Fixed.scan_join (a := 136) (b := 50) (c := 2) h50 r186
  have h54 : block 136 54 = true :=
    Fixed.scan_join (a := 136) (b := 52) (c := 2) h52 r188
  have h56 : block 136 56 = true :=
    Fixed.scan_join (a := 136) (b := 54) (c := 2) h54 r190
  exact h56

end Erdos1045.SecantMatrix.Root96
