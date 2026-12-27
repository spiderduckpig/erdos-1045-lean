module

public import Diameter.MatrixRoot106Mid
import Diameter.BuildGroup0346

@[expose] public section

namespace Erdos1045.SecantMatrix.Root106

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r210 : block 210 2 = true := by decide +kernel

theorem part3 : block 186 26 = true := by
  have h4 : block 186 4 = true :=
    Fixed.scan_join (a := 186) (b := 2) (c := 2) r186 r188
  have h6 : block 186 6 = true :=
    Fixed.scan_join (a := 186) (b := 4) (c := 2) h4 r190
  have h8 : block 186 8 = true :=
    Fixed.scan_join (a := 186) (b := 6) (c := 2) h6 r192
  have h10 : block 186 10 = true :=
    Fixed.scan_join (a := 186) (b := 8) (c := 2) h8 r194
  have h12 : block 186 12 = true :=
    Fixed.scan_join (a := 186) (b := 10) (c := 2) h10 r196
  have h14 : block 186 14 = true :=
    Fixed.scan_join (a := 186) (b := 12) (c := 2) h12 r198
  have h16 : block 186 16 = true :=
    Fixed.scan_join (a := 186) (b := 14) (c := 2) h14 r200
  have h18 : block 186 18 = true :=
    Fixed.scan_join (a := 186) (b := 16) (c := 2) h16 r202
  have h20 : block 186 20 = true :=
    Fixed.scan_join (a := 186) (b := 18) (c := 2) h18 r204
  have h22 : block 186 22 = true :=
    Fixed.scan_join (a := 186) (b := 20) (c := 2) h20 r206
  have h24 : block 186 24 = true :=
    Fixed.scan_join (a := 186) (b := 22) (c := 2) h22 r208
  have h26 : block 186 26 = true :=
    Fixed.scan_join (a := 186) (b := 24) (c := 2) h24 r210
  exact h26

end Erdos1045.SecantMatrix.Root106
