module

public import Diameter.MatrixRoot124Mid
import Diameter.MatrixRoot124Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root124

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r214 : block 214 4 = true := by decide +kernel

private theorem r218 : block 218 4 = true := by decide +kernel

private theorem r222 : block 222 4 = true := by decide +kernel

private theorem r226 : block 226 3 = true := by decide +kernel

private theorem r229 : block 229 3 = true := by decide +kernel

private theorem r232 : block 232 3 = true := by decide +kernel

private theorem r235 : block 235 3 = true := by decide +kernel

private theorem r238 : block 238 3 = true := by decide +kernel

private theorem r241 : block 241 3 = true := by decide +kernel

private theorem r244 : block 244 4 = true := by decide +kernel

theorem part3 : block 214 34 = true := by
  have h8 : block 214 8 = true :=
    Fixed.scan_join (a := 214) (b := 4) (c := 4) r214 r218
  have h12 : block 214 12 = true :=
    Fixed.scan_join (a := 214) (b := 8) (c := 4) h8 r222
  have h15 : block 214 15 = true :=
    Fixed.scan_join (a := 214) (b := 12) (c := 3) h12 r226
  have h18 : block 214 18 = true :=
    Fixed.scan_join (a := 214) (b := 15) (c := 3) h15 r229
  have h21 : block 214 21 = true :=
    Fixed.scan_join (a := 214) (b := 18) (c := 3) h18 r232
  have h24 : block 214 24 = true :=
    Fixed.scan_join (a := 214) (b := 21) (c := 3) h21 r235
  have h27 : block 214 27 = true :=
    Fixed.scan_join (a := 214) (b := 24) (c := 3) h24 r238
  have h30 : block 214 30 = true :=
    Fixed.scan_join (a := 214) (b := 27) (c := 3) h27 r241
  have h34 : block 214 34 = true :=
    Fixed.scan_join (a := 214) (b := 30) (c := 4) h30 r244
  exact h34

end Erdos1045.SecantMatrix.Root124
