module

public import Diameter.MatrixRoot124Mid
import Diameter.BuildGroup0293

@[expose] public section

namespace Erdos1045.SecantMatrix.Root124

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r244 : block 244 2 = true := by decide +kernel

private theorem r246 : block 246 2 = true := by decide +kernel

theorem part3 : block 214 34 = true := by
  have h4 : block 214 4 = true :=
    Fixed.scan_join (a := 214) (b := 2) (c := 2) r214 r216
  have h6 : block 214 6 = true :=
    Fixed.scan_join (a := 214) (b := 4) (c := 2) h4 r218
  have h8 : block 214 8 = true :=
    Fixed.scan_join (a := 214) (b := 6) (c := 2) h6 r220
  have h10 : block 214 10 = true :=
    Fixed.scan_join (a := 214) (b := 8) (c := 2) h8 r222
  have h12 : block 214 12 = true :=
    Fixed.scan_join (a := 214) (b := 10) (c := 2) h10 r224
  have h14 : block 214 14 = true :=
    Fixed.scan_join (a := 214) (b := 12) (c := 2) h12 r226
  have h16 : block 214 16 = true :=
    Fixed.scan_join (a := 214) (b := 14) (c := 2) h14 r228
  have h18 : block 214 18 = true :=
    Fixed.scan_join (a := 214) (b := 16) (c := 2) h16 r230
  have h20 : block 214 20 = true :=
    Fixed.scan_join (a := 214) (b := 18) (c := 2) h18 r232
  have h22 : block 214 22 = true :=
    Fixed.scan_join (a := 214) (b := 20) (c := 2) h20 r234
  have h24 : block 214 24 = true :=
    Fixed.scan_join (a := 214) (b := 22) (c := 2) h22 r236
  have h26 : block 214 26 = true :=
    Fixed.scan_join (a := 214) (b := 24) (c := 2) h24 r238
  have h28 : block 214 28 = true :=
    Fixed.scan_join (a := 214) (b := 26) (c := 2) h26 r240
  have h30 : block 214 30 = true :=
    Fixed.scan_join (a := 214) (b := 28) (c := 2) h28 r242
  have h32 : block 214 32 = true :=
    Fixed.scan_join (a := 214) (b := 30) (c := 2) h30 r244
  have h34 : block 214 34 = true :=
    Fixed.scan_join (a := 214) (b := 32) (c := 2) h32 r246
  exact h34

end Erdos1045.SecantMatrix.Root124
