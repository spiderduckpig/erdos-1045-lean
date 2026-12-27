module

public import Diameter.MatrixRoot120Mid
import Diameter.BuildGroup0306

@[expose] public section

namespace Erdos1045.SecantMatrix.Root120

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

private theorem r200 : block 200 2 = true := by decide +kernel

private theorem r202 : block 202 2 = true := by decide +kernel

private theorem r204 : block 204 2 = true := by decide +kernel

private theorem r206 : block 206 2 = true := by decide +kernel

private theorem r208 : block 208 2 = true := by decide +kernel

theorem part2 : block 173 37 = true := by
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
  have h29 : block 173 29 = true :=
    Fixed.scan_join (a := 173) (b := 27) (c := 2) h27 r200
  have h31 : block 173 31 = true :=
    Fixed.scan_join (a := 173) (b := 29) (c := 2) h29 r202
  have h33 : block 173 33 = true :=
    Fixed.scan_join (a := 173) (b := 31) (c := 2) h31 r204
  have h35 : block 173 35 = true :=
    Fixed.scan_join (a := 173) (b := 33) (c := 2) h33 r206
  have h37 : block 173 37 = true :=
    Fixed.scan_join (a := 173) (b := 35) (c := 2) h35 r208
  exact h37

end Erdos1045.SecantMatrix.Root120
