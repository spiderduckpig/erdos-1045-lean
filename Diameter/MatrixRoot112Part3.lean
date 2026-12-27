module

public import Diameter.MatrixRoot112Mid
import Diameter.MatrixRoot112Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root112

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r194 : block 194 4 = true := by decide +kernel

private theorem r198 : block 198 4 = true := by decide +kernel

private theorem r202 : block 202 4 = true := by decide +kernel

private theorem r206 : block 206 4 = true := by decide +kernel

private theorem r210 : block 210 4 = true := by decide +kernel

private theorem r214 : block 214 4 = true := by decide +kernel

private theorem r218 : block 218 4 = true := by decide +kernel

private theorem r222 : block 222 2 = true := by decide +kernel

theorem part3 : block 194 30 = true := by
  have h8 : block 194 8 = true :=
    Fixed.scan_join (a := 194) (b := 4) (c := 4) r194 r198
  have h12 : block 194 12 = true :=
    Fixed.scan_join (a := 194) (b := 8) (c := 4) h8 r202
  have h16 : block 194 16 = true :=
    Fixed.scan_join (a := 194) (b := 12) (c := 4) h12 r206
  have h20 : block 194 20 = true :=
    Fixed.scan_join (a := 194) (b := 16) (c := 4) h16 r210
  have h24 : block 194 24 = true :=
    Fixed.scan_join (a := 194) (b := 20) (c := 4) h20 r214
  have h28 : block 194 28 = true :=
    Fixed.scan_join (a := 194) (b := 24) (c := 4) h24 r218
  have h30 : block 194 30 = true :=
    Fixed.scan_join (a := 194) (b := 28) (c := 2) h28 r222
  exact h30

end Erdos1045.SecantMatrix.Root112
