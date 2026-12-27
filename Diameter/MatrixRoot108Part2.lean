module

public import Diameter.MatrixRoot108Mid
import Diameter.BuildGroup0340

@[expose] public section

namespace Erdos1045.SecantMatrix.Root108

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r153 : block 153 3 = true := by decide +kernel

private theorem r156 : block 156 3 = true := by decide +kernel

private theorem r159 : block 159 3 = true := by decide +kernel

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

theorem part2 : block 153 33 = true := by
  have h6 : block 153 6 = true :=
    Fixed.scan_join (a := 153) (b := 3) (c := 3) r153 r156
  have h9 : block 153 9 = true :=
    Fixed.scan_join (a := 153) (b := 6) (c := 3) h6 r159
  have h11 : block 153 11 = true :=
    Fixed.scan_join (a := 153) (b := 9) (c := 2) h9 r162
  have h13 : block 153 13 = true :=
    Fixed.scan_join (a := 153) (b := 11) (c := 2) h11 r164
  have h15 : block 153 15 = true :=
    Fixed.scan_join (a := 153) (b := 13) (c := 2) h13 r166
  have h17 : block 153 17 = true :=
    Fixed.scan_join (a := 153) (b := 15) (c := 2) h15 r168
  have h19 : block 153 19 = true :=
    Fixed.scan_join (a := 153) (b := 17) (c := 2) h17 r170
  have h21 : block 153 21 = true :=
    Fixed.scan_join (a := 153) (b := 19) (c := 2) h19 r172
  have h23 : block 153 23 = true :=
    Fixed.scan_join (a := 153) (b := 21) (c := 2) h21 r174
  have h25 : block 153 25 = true :=
    Fixed.scan_join (a := 153) (b := 23) (c := 2) h23 r176
  have h27 : block 153 27 = true :=
    Fixed.scan_join (a := 153) (b := 25) (c := 2) h25 r178
  have h29 : block 153 29 = true :=
    Fixed.scan_join (a := 153) (b := 27) (c := 2) h27 r180
  have h31 : block 153 31 = true :=
    Fixed.scan_join (a := 153) (b := 29) (c := 2) h29 r182
  have h33 : block 153 33 = true :=
    Fixed.scan_join (a := 153) (b := 31) (c := 2) h31 r184
  exact h33

end Erdos1045.SecantMatrix.Root108
