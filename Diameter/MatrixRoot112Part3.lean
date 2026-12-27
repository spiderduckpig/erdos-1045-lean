module

public import Diameter.MatrixRoot112Mid
import Diameter.BuildGroup0333

@[expose] public section

namespace Erdos1045.SecantMatrix.Root112

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r194 : block 194 2 = true := by decide +kernel

private theorem r196 : block 196 2 = true := by decide +kernel

private theorem r198 : block 198 2 = true := by decide +kernel

private theorem r200 : block 200 2 = true := by decide +kernel

private theorem r202 : block 202 2 = true := by decide +kernel

private theorem r204 : block 204 2 = true := by decide +kernel

private theorem r206 : block 206 2 = true := by decide +kernel

private theorem r208 : block 208 2 = true := by decide +kernel

private theorem r210 : block 210 2 = true := by decide +kernel

private theorem r212 : block 212 2 = true := by decide +kernel

private theorem r214 : block 214 2 = true := by decide +kernel

private theorem r216 : block 216 2 = true := by decide +kernel

private theorem r218 : block 218 2 = true := by decide +kernel

private theorem r220 : block 220 2 = true := by decide +kernel

private theorem r222 : block 222 2 = true := by decide +kernel

theorem part3 : block 194 30 = true := by
  have h4 : block 194 4 = true :=
    Fixed.scan_join (a := 194) (b := 2) (c := 2) r194 r196
  have h6 : block 194 6 = true :=
    Fixed.scan_join (a := 194) (b := 4) (c := 2) h4 r198
  have h8 : block 194 8 = true :=
    Fixed.scan_join (a := 194) (b := 6) (c := 2) h6 r200
  have h10 : block 194 10 = true :=
    Fixed.scan_join (a := 194) (b := 8) (c := 2) h8 r202
  have h12 : block 194 12 = true :=
    Fixed.scan_join (a := 194) (b := 10) (c := 2) h10 r204
  have h14 : block 194 14 = true :=
    Fixed.scan_join (a := 194) (b := 12) (c := 2) h12 r206
  have h16 : block 194 16 = true :=
    Fixed.scan_join (a := 194) (b := 14) (c := 2) h14 r208
  have h18 : block 194 18 = true :=
    Fixed.scan_join (a := 194) (b := 16) (c := 2) h16 r210
  have h20 : block 194 20 = true :=
    Fixed.scan_join (a := 194) (b := 18) (c := 2) h18 r212
  have h22 : block 194 22 = true :=
    Fixed.scan_join (a := 194) (b := 20) (c := 2) h20 r214
  have h24 : block 194 24 = true :=
    Fixed.scan_join (a := 194) (b := 22) (c := 2) h22 r216
  have h26 : block 194 26 = true :=
    Fixed.scan_join (a := 194) (b := 24) (c := 2) h24 r218
  have h28 : block 194 28 = true :=
    Fixed.scan_join (a := 194) (b := 26) (c := 2) h26 r220
  have h30 : block 194 30 = true :=
    Fixed.scan_join (a := 194) (b := 28) (c := 2) h28 r222
  exact h30

end Erdos1045.SecantMatrix.Root112
