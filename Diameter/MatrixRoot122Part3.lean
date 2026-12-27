module

public import Diameter.MatrixRoot122Mid
import Diameter.MatrixRoot122Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root122

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r210 : block 210 4 = true := by decide +kernel

private theorem r214 : block 214 4 = true := by decide +kernel

private theorem r218 : block 218 4 = true := by decide +kernel

private theorem r222 : block 222 4 = true := by decide +kernel

private theorem r226 : block 226 3 = true := by decide +kernel

private theorem r229 : block 229 3 = true := by decide +kernel

private theorem r232 : block 232 3 = true := by decide +kernel

private theorem r235 : block 235 3 = true := by decide +kernel

private theorem r238 : block 238 3 = true := by decide +kernel

private theorem r241 : block 241 3 = true := by decide +kernel

theorem part3 : block 210 34 = true := by
  have h8 : block 210 8 = true :=
    Fixed.scan_join (a := 210) (b := 4) (c := 4) r210 r214
  have h12 : block 210 12 = true :=
    Fixed.scan_join (a := 210) (b := 8) (c := 4) h8 r218
  have h16 : block 210 16 = true :=
    Fixed.scan_join (a := 210) (b := 12) (c := 4) h12 r222
  have h19 : block 210 19 = true :=
    Fixed.scan_join (a := 210) (b := 16) (c := 3) h16 r226
  have h22 : block 210 22 = true :=
    Fixed.scan_join (a := 210) (b := 19) (c := 3) h19 r229
  have h25 : block 210 25 = true :=
    Fixed.scan_join (a := 210) (b := 22) (c := 3) h22 r232
  have h28 : block 210 28 = true :=
    Fixed.scan_join (a := 210) (b := 25) (c := 3) h25 r235
  have h31 : block 210 31 = true :=
    Fixed.scan_join (a := 210) (b := 28) (c := 3) h28 r238
  have h34 : block 210 34 = true :=
    Fixed.scan_join (a := 210) (b := 31) (c := 3) h31 r241
  exact h34

end Erdos1045.SecantMatrix.Root122
