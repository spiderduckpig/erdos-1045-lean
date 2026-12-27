module

public import Diameter.MatrixRoot92Input
import Diameter.BuildGroup0265

@[expose] public section

namespace Erdos1045.SecantMatrix.Root92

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

private theorem r154 : block 154 3 = true := by decide +kernel

private theorem r157 : block 157 3 = true := by decide +kernel

private theorem r160 : block 160 3 = true := by decide +kernel

private theorem r163 : block 163 3 = true := by decide +kernel

private theorem r166 : block 166 3 = true := by decide +kernel

private theorem r169 : block 169 3 = true := by decide +kernel

private theorem r172 : block 172 2 = true := by decide +kernel

private theorem r174 : block 174 2 = true := by decide +kernel

private theorem r176 : block 176 2 = true := by decide +kernel

private theorem r178 : block 178 2 = true := by decide +kernel

private theorem r180 : block 180 2 = true := by decide +kernel

private theorem r182 : block 182 2 = true := by decide +kernel

theorem part1 : block 130 54 = true := by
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
  have h27 : block 130 27 = true :=
    Fixed.scan_join (a := 130) (b := 24) (c := 3) h24 r154
  have h30 : block 130 30 = true :=
    Fixed.scan_join (a := 130) (b := 27) (c := 3) h27 r157
  have h33 : block 130 33 = true :=
    Fixed.scan_join (a := 130) (b := 30) (c := 3) h30 r160
  have h36 : block 130 36 = true :=
    Fixed.scan_join (a := 130) (b := 33) (c := 3) h33 r163
  have h39 : block 130 39 = true :=
    Fixed.scan_join (a := 130) (b := 36) (c := 3) h36 r166
  have h42 : block 130 42 = true :=
    Fixed.scan_join (a := 130) (b := 39) (c := 3) h39 r169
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
  have h54 : block 130 54 = true :=
    Fixed.scan_join (a := 130) (b := 52) (c := 2) h52 r182
  exact h54

end Erdos1045.SecantMatrix.Root92
