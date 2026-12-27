module

public import Diameter.MatrixRoot116Mid
import Diameter.BuildGroup0282

@[expose] public section

namespace Erdos1045.SecantMatrix.Root116

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r224 : block 224 2 = true := by decide +kernel

private theorem r226 : block 226 2 = true := by decide +kernel

private theorem r228 : block 228 2 = true := by decide +kernel

private theorem r230 : block 230 2 = true := by decide +kernel

theorem part3 : block 198 34 = true := by
  have h4 : block 198 4 = true :=
    Fixed.scan_join (a := 198) (b := 2) (c := 2) r198 r200
  have h6 : block 198 6 = true :=
    Fixed.scan_join (a := 198) (b := 4) (c := 2) h4 r202
  have h8 : block 198 8 = true :=
    Fixed.scan_join (a := 198) (b := 6) (c := 2) h6 r204
  have h10 : block 198 10 = true :=
    Fixed.scan_join (a := 198) (b := 8) (c := 2) h8 r206
  have h12 : block 198 12 = true :=
    Fixed.scan_join (a := 198) (b := 10) (c := 2) h10 r208
  have h14 : block 198 14 = true :=
    Fixed.scan_join (a := 198) (b := 12) (c := 2) h12 r210
  have h16 : block 198 16 = true :=
    Fixed.scan_join (a := 198) (b := 14) (c := 2) h14 r212
  have h18 : block 198 18 = true :=
    Fixed.scan_join (a := 198) (b := 16) (c := 2) h16 r214
  have h20 : block 198 20 = true :=
    Fixed.scan_join (a := 198) (b := 18) (c := 2) h18 r216
  have h22 : block 198 22 = true :=
    Fixed.scan_join (a := 198) (b := 20) (c := 2) h20 r218
  have h24 : block 198 24 = true :=
    Fixed.scan_join (a := 198) (b := 22) (c := 2) h22 r220
  have h26 : block 198 26 = true :=
    Fixed.scan_join (a := 198) (b := 24) (c := 2) h24 r222
  have h28 : block 198 28 = true :=
    Fixed.scan_join (a := 198) (b := 26) (c := 2) h26 r224
  have h30 : block 198 30 = true :=
    Fixed.scan_join (a := 198) (b := 28) (c := 2) h28 r226
  have h32 : block 198 32 = true :=
    Fixed.scan_join (a := 198) (b := 30) (c := 2) h30 r228
  have h34 : block 198 34 = true :=
    Fixed.scan_join (a := 198) (b := 32) (c := 2) h32 r230
  exact h34

end Erdos1045.SecantMatrix.Root116
