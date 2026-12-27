module

public import Diameter.MatrixRoot100Mid

@[expose] public section

namespace Erdos1045.SecantMatrix.Root100

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r173 : block 173 1 = true := by decide +kernel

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

private theorem r196 : block 196 2 = true := by decide +kernel

private theorem r198 : block 198 2 = true := by decide +kernel

theorem part3 : block 173 27 = true := by
  have h3 : block 173 3 = true :=
    Fixed.scan_join (a := 173) (b := 1) (c := 2) r173 r174
  have h5 : block 173 5 = true :=
    Fixed.scan_join (a := 173) (b := 3) (c := 2) h3 r176
  have h7 : block 173 7 = true :=
    Fixed.scan_join (a := 173) (b := 5) (c := 2) h5 r178
  have h9 : block 173 9 = true :=
    Fixed.scan_join (a := 173) (b := 7) (c := 2) h7 r180
  have h11 : block 173 11 = true :=
    Fixed.scan_join (a := 173) (b := 9) (c := 2) h9 r182
  have h13 : block 173 13 = true :=
    Fixed.scan_join (a := 173) (b := 11) (c := 2) h11 r184
  have h15 : block 173 15 = true :=
    Fixed.scan_join (a := 173) (b := 13) (c := 2) h13 r186
  have h17 : block 173 17 = true :=
    Fixed.scan_join (a := 173) (b := 15) (c := 2) h15 r188
  have h19 : block 173 19 = true :=
    Fixed.scan_join (a := 173) (b := 17) (c := 2) h17 r190
  have h21 : block 173 21 = true :=
    Fixed.scan_join (a := 173) (b := 19) (c := 2) h19 r192
  have h23 : block 173 23 = true :=
    Fixed.scan_join (a := 173) (b := 21) (c := 2) h21 r194
  have h25 : block 173 25 = true :=
    Fixed.scan_join (a := 173) (b := 23) (c := 2) h23 r196
  have h27 : block 173 27 = true :=
    Fixed.scan_join (a := 173) (b := 25) (c := 2) h25 r198
  exact h27

end Erdos1045.SecantMatrix.Root100
