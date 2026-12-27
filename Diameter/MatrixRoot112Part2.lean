module

public import Diameter.MatrixRoot112Mid

@[expose] public section

namespace Erdos1045.SecantMatrix.Root112

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r182 : block 182 2 = true := by decide +kernel

private theorem r184 : block 184 2 = true := by decide +kernel

private theorem r186 : block 186 2 = true := by decide +kernel

private theorem r188 : block 188 2 = true := by decide +kernel

private theorem r190 : block 190 2 = true := by decide +kernel

private theorem r192 : block 192 2 = true := by decide +kernel

theorem part2 : block 158 36 = true := by
  have h4 : block 158 4 = true :=
    Fixed.scan_join (a := 158) (b := 2) (c := 2) r158 r160
  have h6 : block 158 6 = true :=
    Fixed.scan_join (a := 158) (b := 4) (c := 2) h4 r162
  have h8 : block 158 8 = true :=
    Fixed.scan_join (a := 158) (b := 6) (c := 2) h6 r164
  have h10 : block 158 10 = true :=
    Fixed.scan_join (a := 158) (b := 8) (c := 2) h8 r166
  have h12 : block 158 12 = true :=
    Fixed.scan_join (a := 158) (b := 10) (c := 2) h10 r168
  have h14 : block 158 14 = true :=
    Fixed.scan_join (a := 158) (b := 12) (c := 2) h12 r170
  have h16 : block 158 16 = true :=
    Fixed.scan_join (a := 158) (b := 14) (c := 2) h14 r172
  have h18 : block 158 18 = true :=
    Fixed.scan_join (a := 158) (b := 16) (c := 2) h16 r174
  have h20 : block 158 20 = true :=
    Fixed.scan_join (a := 158) (b := 18) (c := 2) h18 r176
  have h22 : block 158 22 = true :=
    Fixed.scan_join (a := 158) (b := 20) (c := 2) h20 r178
  have h24 : block 158 24 = true :=
    Fixed.scan_join (a := 158) (b := 22) (c := 2) h22 r180
  have h26 : block 158 26 = true :=
    Fixed.scan_join (a := 158) (b := 24) (c := 2) h24 r182
  have h28 : block 158 28 = true :=
    Fixed.scan_join (a := 158) (b := 26) (c := 2) h26 r184
  have h30 : block 158 30 = true :=
    Fixed.scan_join (a := 158) (b := 28) (c := 2) h28 r186
  have h32 : block 158 32 = true :=
    Fixed.scan_join (a := 158) (b := 30) (c := 2) h30 r188
  have h34 : block 158 34 = true :=
    Fixed.scan_join (a := 158) (b := 32) (c := 2) h32 r190
  have h36 : block 158 36 = true :=
    Fixed.scan_join (a := 158) (b := 34) (c := 2) h34 r192
  exact h36

end Erdos1045.SecantMatrix.Root112
