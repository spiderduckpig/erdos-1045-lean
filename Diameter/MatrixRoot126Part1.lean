module

public import Diameter.MatrixRoot126Input
import Diameter.BuildGroup0169

@[expose] public section

namespace Erdos1045.SecantMatrix.Root126

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r130 : block 130 3 = true := by decide +kernel

private theorem r133 : block 133 3 = true := by decide +kernel

private theorem r136 : block 136 3 = true := by decide +kernel

private theorem r139 : block 139 3 = true := by decide +kernel

private theorem r142 : block 142 3 = true := by decide +kernel

private theorem r145 : block 145 3 = true := by decide +kernel

private theorem r148 : block 148 3 = true := by decide +kernel

private theorem r151 : block 151 3 = true := by decide +kernel

private theorem r154 : block 154 2 = true := by decide +kernel

private theorem r156 : block 156 2 = true := by decide +kernel

private theorem r158 : block 158 2 = true := by decide +kernel

private theorem r160 : block 160 2 = true := by decide +kernel

private theorem r162 : block 162 2 = true := by decide +kernel

private theorem r164 : block 164 2 = true := by decide +kernel

private theorem r166 : block 166 2 = true := by decide +kernel

private theorem r168 : block 168 2 = true := by decide +kernel

private theorem r170 : block 170 2 = true := by decide +kernel

private theorem r172 : block 172 2 = true := by decide +kernel

private theorem r174 : block 174 2 = true := by decide +kernel

private theorem r176 : block 176 2 = true := by decide +kernel

private theorem r178 : block 178 2 = true := by decide +kernel

private theorem r180 : block 180 2 = true := by decide +kernel

theorem part1 : block 130 52 = true := by
  have h6 : block 130 6 = true :=
    Fixed.scan_join (a := 130) (b := 3) (c := 3) r130 r133
  have h9 : block 130 9 = true :=
    Fixed.scan_join (a := 130) (b := 6) (c := 3) h6 r136
  have h12 : block 130 12 = true :=
    Fixed.scan_join (a := 130) (b := 9) (c := 3) h9 r139
  have h15 : block 130 15 = true :=
    Fixed.scan_join (a := 130) (b := 12) (c := 3) h12 r142
  have h18 : block 130 18 = true :=
    Fixed.scan_join (a := 130) (b := 15) (c := 3) h15 r145
  have h21 : block 130 21 = true :=
    Fixed.scan_join (a := 130) (b := 18) (c := 3) h18 r148
  have h24 : block 130 24 = true :=
    Fixed.scan_join (a := 130) (b := 21) (c := 3) h21 r151
  have h26 : block 130 26 = true :=
    Fixed.scan_join (a := 130) (b := 24) (c := 2) h24 r154
  have h28 : block 130 28 = true :=
    Fixed.scan_join (a := 130) (b := 26) (c := 2) h26 r156
  have h30 : block 130 30 = true :=
    Fixed.scan_join (a := 130) (b := 28) (c := 2) h28 r158
  have h32 : block 130 32 = true :=
    Fixed.scan_join (a := 130) (b := 30) (c := 2) h30 r160
  have h34 : block 130 34 = true :=
    Fixed.scan_join (a := 130) (b := 32) (c := 2) h32 r162
  have h36 : block 130 36 = true :=
    Fixed.scan_join (a := 130) (b := 34) (c := 2) h34 r164
  have h38 : block 130 38 = true :=
    Fixed.scan_join (a := 130) (b := 36) (c := 2) h36 r166
  have h40 : block 130 40 = true :=
    Fixed.scan_join (a := 130) (b := 38) (c := 2) h38 r168
  have h42 : block 130 42 = true :=
    Fixed.scan_join (a := 130) (b := 40) (c := 2) h40 r170
  have h44 : block 130 44 = true :=
    Fixed.scan_join (a := 130) (b := 42) (c := 2) h42 r172
  have h46 : block 130 46 = true :=
    Fixed.scan_join (a := 130) (b := 44) (c := 2) h44 r174
  have h48 : block 130 48 = true :=
    Fixed.scan_join (a := 130) (b := 46) (c := 2) h46 r176
  have h50 : block 130 50 = true :=
    Fixed.scan_join (a := 130) (b := 48) (c := 2) h48 r178
  have h52 : block 130 52 = true :=
    Fixed.scan_join (a := 130) (b := 50) (c := 2) h50 r180
  exact h52

end Erdos1045.SecantMatrix.Root126
