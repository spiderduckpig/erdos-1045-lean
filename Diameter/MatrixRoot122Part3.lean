module

public import Diameter.MatrixRoot122Mid
import Diameter.BuildGroup0286

@[expose] public section

namespace Erdos1045.SecantMatrix.Root122

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r236 : block 236 2 = true := by decide +kernel

private theorem r238 : block 238 2 = true := by decide +kernel

private theorem r240 : block 240 2 = true := by decide +kernel

private theorem r242 : block 242 2 = true := by decide +kernel

theorem part3 : block 210 34 = true := by
  have h4 : block 210 4 = true :=
    Fixed.scan_join (a := 210) (b := 2) (c := 2) r210 r212
  have h6 : block 210 6 = true :=
    Fixed.scan_join (a := 210) (b := 4) (c := 2) h4 r214
  have h8 : block 210 8 = true :=
    Fixed.scan_join (a := 210) (b := 6) (c := 2) h6 r216
  have h10 : block 210 10 = true :=
    Fixed.scan_join (a := 210) (b := 8) (c := 2) h8 r218
  have h12 : block 210 12 = true :=
    Fixed.scan_join (a := 210) (b := 10) (c := 2) h10 r220
  have h14 : block 210 14 = true :=
    Fixed.scan_join (a := 210) (b := 12) (c := 2) h12 r222
  have h16 : block 210 16 = true :=
    Fixed.scan_join (a := 210) (b := 14) (c := 2) h14 r224
  have h18 : block 210 18 = true :=
    Fixed.scan_join (a := 210) (b := 16) (c := 2) h16 r226
  have h20 : block 210 20 = true :=
    Fixed.scan_join (a := 210) (b := 18) (c := 2) h18 r228
  have h22 : block 210 22 = true :=
    Fixed.scan_join (a := 210) (b := 20) (c := 2) h20 r230
  have h24 : block 210 24 = true :=
    Fixed.scan_join (a := 210) (b := 22) (c := 2) h22 r232
  have h26 : block 210 26 = true :=
    Fixed.scan_join (a := 210) (b := 24) (c := 2) h24 r234
  have h28 : block 210 28 = true :=
    Fixed.scan_join (a := 210) (b := 26) (c := 2) h26 r236
  have h30 : block 210 30 = true :=
    Fixed.scan_join (a := 210) (b := 28) (c := 2) h28 r238
  have h32 : block 210 32 = true :=
    Fixed.scan_join (a := 210) (b := 30) (c := 2) h30 r240
  have h34 : block 210 34 = true :=
    Fixed.scan_join (a := 210) (b := 32) (c := 2) h32 r242
  exact h34

end Erdos1045.SecantMatrix.Root122
