module

public import Diameter.MatrixRoot102Mid

@[expose] public section

namespace Erdos1045.SecantMatrix.Root102

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

theorem part3 : block 178 26 = true := by
  have h4 : block 178 4 = true :=
    Fixed.scan_join (a := 178) (b := 2) (c := 2) r178 r180
  have h6 : block 178 6 = true :=
    Fixed.scan_join (a := 178) (b := 4) (c := 2) h4 r182
  have h8 : block 178 8 = true :=
    Fixed.scan_join (a := 178) (b := 6) (c := 2) h6 r184
  have h10 : block 178 10 = true :=
    Fixed.scan_join (a := 178) (b := 8) (c := 2) h8 r186
  have h12 : block 178 12 = true :=
    Fixed.scan_join (a := 178) (b := 10) (c := 2) h10 r188
  have h14 : block 178 14 = true :=
    Fixed.scan_join (a := 178) (b := 12) (c := 2) h12 r190
  have h16 : block 178 16 = true :=
    Fixed.scan_join (a := 178) (b := 14) (c := 2) h14 r192
  have h18 : block 178 18 = true :=
    Fixed.scan_join (a := 178) (b := 16) (c := 2) h16 r194
  have h20 : block 178 20 = true :=
    Fixed.scan_join (a := 178) (b := 18) (c := 2) h18 r196
  have h22 : block 178 22 = true :=
    Fixed.scan_join (a := 178) (b := 20) (c := 2) h20 r198
  have h24 : block 178 24 = true :=
    Fixed.scan_join (a := 178) (b := 22) (c := 2) h22 r200
  have h26 : block 178 26 = true :=
    Fixed.scan_join (a := 178) (b := 24) (c := 2) h24 r202
  exact h26

end Erdos1045.SecantMatrix.Root102
