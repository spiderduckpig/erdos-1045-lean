module

public import Diameter.MatrixRoot118Mid
import Diameter.MatrixRoot118Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root118

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r202 : block 202 4 = true := by decide +kernel

private theorem r206 : block 206 4 = true := by decide +kernel

private theorem r210 : block 210 4 = true := by decide +kernel

private theorem r214 : block 214 4 = true := by decide +kernel

private theorem r218 : block 218 4 = true := by decide +kernel

private theorem r222 : block 222 4 = true := by decide +kernel

private theorem r226 : block 226 3 = true := by decide +kernel

private theorem r229 : block 229 3 = true := by decide +kernel

private theorem r232 : block 232 4 = true := by decide +kernel

theorem part3 : block 202 34 = true := by
  have h8 : block 202 8 = true :=
    Fixed.scan_join (a := 202) (b := 4) (c := 4) r202 r206
  have h12 : block 202 12 = true :=
    Fixed.scan_join (a := 202) (b := 8) (c := 4) h8 r210
  have h16 : block 202 16 = true :=
    Fixed.scan_join (a := 202) (b := 12) (c := 4) h12 r214
  have h20 : block 202 20 = true :=
    Fixed.scan_join (a := 202) (b := 16) (c := 4) h16 r218
  have h24 : block 202 24 = true :=
    Fixed.scan_join (a := 202) (b := 20) (c := 4) h20 r222
  have h27 : block 202 27 = true :=
    Fixed.scan_join (a := 202) (b := 24) (c := 3) h24 r226
  have h30 : block 202 30 = true :=
    Fixed.scan_join (a := 202) (b := 27) (c := 3) h27 r229
  have h34 : block 202 34 = true :=
    Fixed.scan_join (a := 202) (b := 30) (c := 4) h30 r232
  exact h34

end Erdos1045.SecantMatrix.Root118
