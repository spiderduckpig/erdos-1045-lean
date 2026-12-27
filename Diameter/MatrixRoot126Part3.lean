module

public import Diameter.MatrixRoot126Mid
import Diameter.MatrixRoot126Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root126

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r222 : block 222 4 = true := by decide +kernel

private theorem r226 : block 226 3 = true := by decide +kernel

private theorem r229 : block 229 3 = true := by decide +kernel

private theorem r232 : block 232 3 = true := by decide +kernel

private theorem r235 : block 235 3 = true := by decide +kernel

private theorem r238 : block 238 3 = true := by decide +kernel

private theorem r241 : block 241 3 = true := by decide +kernel

private theorem r244 : block 244 3 = true := by decide +kernel

private theorem r247 : block 247 3 = true := by decide +kernel

private theorem r250 : block 250 2 = true := by decide +kernel

theorem part3 : block 222 30 = true := by
  have h7 : block 222 7 = true :=
    Fixed.scan_join (a := 222) (b := 4) (c := 3) r222 r226
  have h10 : block 222 10 = true :=
    Fixed.scan_join (a := 222) (b := 7) (c := 3) h7 r229
  have h13 : block 222 13 = true :=
    Fixed.scan_join (a := 222) (b := 10) (c := 3) h10 r232
  have h16 : block 222 16 = true :=
    Fixed.scan_join (a := 222) (b := 13) (c := 3) h13 r235
  have h19 : block 222 19 = true :=
    Fixed.scan_join (a := 222) (b := 16) (c := 3) h16 r238
  have h22 : block 222 22 = true :=
    Fixed.scan_join (a := 222) (b := 19) (c := 3) h19 r241
  have h25 : block 222 25 = true :=
    Fixed.scan_join (a := 222) (b := 22) (c := 3) h22 r244
  have h28 : block 222 28 = true :=
    Fixed.scan_join (a := 222) (b := 25) (c := 3) h25 r247
  have h30 : block 222 30 = true :=
    Fixed.scan_join (a := 222) (b := 28) (c := 2) h28 r250
  exact h30

end Erdos1045.SecantMatrix.Root126
