module

public import Diameter.MatrixRoot118Mid
import Diameter.BuildGroup0310

@[expose] public section

namespace Erdos1045.SecantMatrix.Root118

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r232 : block 232 2 = true := by decide +kernel

private theorem r234 : block 234 2 = true := by decide +kernel

theorem part3 : block 202 34 = true := by
  have h4 : block 202 4 = true :=
    Fixed.scan_join (a := 202) (b := 2) (c := 2) r202 r204
  have h6 : block 202 6 = true :=
    Fixed.scan_join (a := 202) (b := 4) (c := 2) h4 r206
  have h8 : block 202 8 = true :=
    Fixed.scan_join (a := 202) (b := 6) (c := 2) h6 r208
  have h10 : block 202 10 = true :=
    Fixed.scan_join (a := 202) (b := 8) (c := 2) h8 r210
  have h12 : block 202 12 = true :=
    Fixed.scan_join (a := 202) (b := 10) (c := 2) h10 r212
  have h14 : block 202 14 = true :=
    Fixed.scan_join (a := 202) (b := 12) (c := 2) h12 r214
  have h16 : block 202 16 = true :=
    Fixed.scan_join (a := 202) (b := 14) (c := 2) h14 r216
  have h18 : block 202 18 = true :=
    Fixed.scan_join (a := 202) (b := 16) (c := 2) h16 r218
  have h20 : block 202 20 = true :=
    Fixed.scan_join (a := 202) (b := 18) (c := 2) h18 r220
  have h22 : block 202 22 = true :=
    Fixed.scan_join (a := 202) (b := 20) (c := 2) h20 r222
  have h24 : block 202 24 = true :=
    Fixed.scan_join (a := 202) (b := 22) (c := 2) h22 r224
  have h26 : block 202 26 = true :=
    Fixed.scan_join (a := 202) (b := 24) (c := 2) h24 r226
  have h28 : block 202 28 = true :=
    Fixed.scan_join (a := 202) (b := 26) (c := 2) h26 r228
  have h30 : block 202 30 = true :=
    Fixed.scan_join (a := 202) (b := 28) (c := 2) h28 r230
  have h32 : block 202 32 = true :=
    Fixed.scan_join (a := 202) (b := 30) (c := 2) h30 r232
  have h34 : block 202 34 = true :=
    Fixed.scan_join (a := 202) (b := 32) (c := 2) h32 r234
  exact h34

end Erdos1045.SecantMatrix.Root118
