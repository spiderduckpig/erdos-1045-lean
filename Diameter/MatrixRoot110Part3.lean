module

public import Diameter.MatrixRoot110Mid
import Diameter.MatrixRoot110Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root110

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r190 : block 190 4 = true := by decide +kernel

private theorem r194 : block 194 4 = true := by decide +kernel

private theorem r198 : block 198 4 = true := by decide +kernel

private theorem r202 : block 202 4 = true := by decide +kernel

private theorem r206 : block 206 4 = true := by decide +kernel

private theorem r210 : block 210 4 = true := by decide +kernel

private theorem r214 : block 214 4 = true := by decide +kernel

private theorem r218 : block 218 2 = true := by decide +kernel

theorem part3 : block 190 30 = true := by
  have h8 : block 190 8 = true :=
    Fixed.scan_join (a := 190) (b := 4) (c := 4) r190 r194
  have h12 : block 190 12 = true :=
    Fixed.scan_join (a := 190) (b := 8) (c := 4) h8 r198
  have h16 : block 190 16 = true :=
    Fixed.scan_join (a := 190) (b := 12) (c := 4) h12 r202
  have h20 : block 190 20 = true :=
    Fixed.scan_join (a := 190) (b := 16) (c := 4) h16 r206
  have h24 : block 190 24 = true :=
    Fixed.scan_join (a := 190) (b := 20) (c := 4) h20 r210
  have h28 : block 190 28 = true :=
    Fixed.scan_join (a := 190) (b := 24) (c := 4) h24 r214
  have h30 : block 190 30 = true :=
    Fixed.scan_join (a := 190) (b := 28) (c := 2) h28 r218
  exact h30

end Erdos1045.SecantMatrix.Root110
