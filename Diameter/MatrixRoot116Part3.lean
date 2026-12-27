module

public import Diameter.MatrixRoot116Mid
import Diameter.MatrixRoot116Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root116

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r198 : block 198 4 = true := by decide +kernel

private theorem r202 : block 202 4 = true := by decide +kernel

private theorem r206 : block 206 4 = true := by decide +kernel

private theorem r210 : block 210 4 = true := by decide +kernel

private theorem r214 : block 214 4 = true := by decide +kernel

private theorem r218 : block 218 4 = true := by decide +kernel

private theorem r222 : block 222 4 = true := by decide +kernel

private theorem r226 : block 226 3 = true := by decide +kernel

private theorem r229 : block 229 3 = true := by decide +kernel

theorem part3 : block 198 34 = true := by
  have h8 : block 198 8 = true :=
    Fixed.scan_join (a := 198) (b := 4) (c := 4) r198 r202
  have h12 : block 198 12 = true :=
    Fixed.scan_join (a := 198) (b := 8) (c := 4) h8 r206
  have h16 : block 198 16 = true :=
    Fixed.scan_join (a := 198) (b := 12) (c := 4) h12 r210
  have h20 : block 198 20 = true :=
    Fixed.scan_join (a := 198) (b := 16) (c := 4) h16 r214
  have h24 : block 198 24 = true :=
    Fixed.scan_join (a := 198) (b := 20) (c := 4) h20 r218
  have h28 : block 198 28 = true :=
    Fixed.scan_join (a := 198) (b := 24) (c := 4) h24 r222
  have h31 : block 198 31 = true :=
    Fixed.scan_join (a := 198) (b := 28) (c := 3) h28 r226
  have h34 : block 198 34 = true :=
    Fixed.scan_join (a := 198) (b := 31) (c := 3) h31 r229
  exact h34

end Erdos1045.SecantMatrix.Root116
