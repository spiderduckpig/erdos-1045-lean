module

public import Diameter.MatrixRoot126Mid
import Diameter.BuildGroup0304

@[expose] public section

namespace Erdos1045.SecantMatrix.Root126

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r244 : block 244 2 = true := by decide +kernel

private theorem r246 : block 246 2 = true := by decide +kernel

private theorem r248 : block 248 2 = true := by decide +kernel

private theorem r250 : block 250 2 = true := by decide +kernel

theorem part3 : block 222 30 = true := by
  have h4 : block 222 4 = true :=
    Fixed.scan_join (a := 222) (b := 2) (c := 2) r222 r224
  have h6 : block 222 6 = true :=
    Fixed.scan_join (a := 222) (b := 4) (c := 2) h4 r226
  have h8 : block 222 8 = true :=
    Fixed.scan_join (a := 222) (b := 6) (c := 2) h6 r228
  have h10 : block 222 10 = true :=
    Fixed.scan_join (a := 222) (b := 8) (c := 2) h8 r230
  have h12 : block 222 12 = true :=
    Fixed.scan_join (a := 222) (b := 10) (c := 2) h10 r232
  have h14 : block 222 14 = true :=
    Fixed.scan_join (a := 222) (b := 12) (c := 2) h12 r234
  have h16 : block 222 16 = true :=
    Fixed.scan_join (a := 222) (b := 14) (c := 2) h14 r236
  have h18 : block 222 18 = true :=
    Fixed.scan_join (a := 222) (b := 16) (c := 2) h16 r238
  have h20 : block 222 20 = true :=
    Fixed.scan_join (a := 222) (b := 18) (c := 2) h18 r240
  have h22 : block 222 22 = true :=
    Fixed.scan_join (a := 222) (b := 20) (c := 2) h20 r242
  have h24 : block 222 24 = true :=
    Fixed.scan_join (a := 222) (b := 22) (c := 2) h22 r244
  have h26 : block 222 26 = true :=
    Fixed.scan_join (a := 222) (b := 24) (c := 2) h24 r246
  have h28 : block 222 28 = true :=
    Fixed.scan_join (a := 222) (b := 26) (c := 2) h26 r248
  have h30 : block 222 30 = true :=
    Fixed.scan_join (a := 222) (b := 28) (c := 2) h28 r250
  exact h30

end Erdos1045.SecantMatrix.Root126
