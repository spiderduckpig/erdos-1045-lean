module

public import Diameter.MatrixRoot116Mid
import Diameter.BuildGroup0330

@[expose] public section

namespace Erdos1045.SecantMatrix.Root116

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r163 : block 163 1 = true := by decide +kernel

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

private theorem r194 : block 194 2 = true := by decide +kernel

private theorem r196 : block 196 2 = true := by decide +kernel

theorem part2 : block 163 35 = true := by
  have h3 : block 163 3 = true :=
    Fixed.scan_join (a := 163) (b := 1) (c := 2) r163 r164
  have h5 : block 163 5 = true :=
    Fixed.scan_join (a := 163) (b := 3) (c := 2) h3 r166
  have h7 : block 163 7 = true :=
    Fixed.scan_join (a := 163) (b := 5) (c := 2) h5 r168
  have h9 : block 163 9 = true :=
    Fixed.scan_join (a := 163) (b := 7) (c := 2) h7 r170
  have h11 : block 163 11 = true :=
    Fixed.scan_join (a := 163) (b := 9) (c := 2) h9 r172
  have h13 : block 163 13 = true :=
    Fixed.scan_join (a := 163) (b := 11) (c := 2) h11 r174
  have h15 : block 163 15 = true :=
    Fixed.scan_join (a := 163) (b := 13) (c := 2) h13 r176
  have h17 : block 163 17 = true :=
    Fixed.scan_join (a := 163) (b := 15) (c := 2) h15 r178
  have h19 : block 163 19 = true :=
    Fixed.scan_join (a := 163) (b := 17) (c := 2) h17 r180
  have h21 : block 163 21 = true :=
    Fixed.scan_join (a := 163) (b := 19) (c := 2) h19 r182
  have h23 : block 163 23 = true :=
    Fixed.scan_join (a := 163) (b := 21) (c := 2) h21 r184
  have h25 : block 163 25 = true :=
    Fixed.scan_join (a := 163) (b := 23) (c := 2) h23 r186
  have h27 : block 163 27 = true :=
    Fixed.scan_join (a := 163) (b := 25) (c := 2) h25 r188
  have h29 : block 163 29 = true :=
    Fixed.scan_join (a := 163) (b := 27) (c := 2) h27 r190
  have h31 : block 163 31 = true :=
    Fixed.scan_join (a := 163) (b := 29) (c := 2) h29 r192
  have h33 : block 163 33 = true :=
    Fixed.scan_join (a := 163) (b := 31) (c := 2) h31 r194
  have h35 : block 163 35 = true :=
    Fixed.scan_join (a := 163) (b := 33) (c := 2) h33 r196
  exact h35

end Erdos1045.SecantMatrix.Root116
