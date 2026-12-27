module

public import Diameter.MatrixRoot98Input
import Diameter.BuildGroup0251

@[expose] public section

namespace Erdos1045.SecantMatrix.Root98

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r192 : block 192 2 = true := by decide +kernel

private theorem r194 : block 194 2 = true := by decide +kernel

theorem part1 : block 142 54 = true := by
  have h6 : block 142 6 = true :=
    Fixed.scan_join (a := 142) (b := 3) (c := 3) r142 r145
  have h9 : block 142 9 = true :=
    Fixed.scan_join (a := 142) (b := 6) (c := 3) h6 r148
  have h12 : block 142 12 = true :=
    Fixed.scan_join (a := 142) (b := 9) (c := 3) h9 r151
  have h15 : block 142 15 = true :=
    Fixed.scan_join (a := 142) (b := 12) (c := 3) h12 r154
  have h18 : block 142 18 = true :=
    Fixed.scan_join (a := 142) (b := 15) (c := 3) h15 r157
  have h21 : block 142 21 = true :=
    Fixed.scan_join (a := 142) (b := 18) (c := 3) h18 r160
  have h24 : block 142 24 = true :=
    Fixed.scan_join (a := 142) (b := 21) (c := 3) h21 r163
  have h26 : block 142 26 = true :=
    Fixed.scan_join (a := 142) (b := 24) (c := 2) h24 r166
  have h28 : block 142 28 = true :=
    Fixed.scan_join (a := 142) (b := 26) (c := 2) h26 r168
  have h30 : block 142 30 = true :=
    Fixed.scan_join (a := 142) (b := 28) (c := 2) h28 r170
  have h32 : block 142 32 = true :=
    Fixed.scan_join (a := 142) (b := 30) (c := 2) h30 r172
  have h34 : block 142 34 = true :=
    Fixed.scan_join (a := 142) (b := 32) (c := 2) h32 r174
  have h36 : block 142 36 = true :=
    Fixed.scan_join (a := 142) (b := 34) (c := 2) h34 r176
  have h38 : block 142 38 = true :=
    Fixed.scan_join (a := 142) (b := 36) (c := 2) h36 r178
  have h40 : block 142 40 = true :=
    Fixed.scan_join (a := 142) (b := 38) (c := 2) h38 r180
  have h42 : block 142 42 = true :=
    Fixed.scan_join (a := 142) (b := 40) (c := 2) h40 r182
  have h44 : block 142 44 = true :=
    Fixed.scan_join (a := 142) (b := 42) (c := 2) h42 r184
  have h46 : block 142 46 = true :=
    Fixed.scan_join (a := 142) (b := 44) (c := 2) h44 r186
  have h48 : block 142 48 = true :=
    Fixed.scan_join (a := 142) (b := 46) (c := 2) h46 r188
  have h50 : block 142 50 = true :=
    Fixed.scan_join (a := 142) (b := 48) (c := 2) h48 r190
  have h52 : block 142 52 = true :=
    Fixed.scan_join (a := 142) (b := 50) (c := 2) h50 r192
  have h54 : block 142 54 = true :=
    Fixed.scan_join (a := 142) (b := 52) (c := 2) h52 r194
  exact h54

end Erdos1045.SecantMatrix.Root98
