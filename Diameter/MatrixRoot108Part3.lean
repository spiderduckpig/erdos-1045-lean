module

public import Diameter.MatrixRoot108Mid
import Diameter.MatrixRoot108Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root108

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r186 : block 186 4 = true := by decide +kernel

private theorem r190 : block 190 4 = true := by decide +kernel

private theorem r194 : block 194 4 = true := by decide +kernel

private theorem r198 : block 198 4 = true := by decide +kernel

private theorem r202 : block 202 4 = true := by decide +kernel

private theorem r206 : block 206 4 = true := by decide +kernel

private theorem r210 : block 210 4 = true := by decide +kernel

private theorem r214 : block 214 2 = true := by decide +kernel

theorem part3 : block 186 30 = true := by
  have h8 : block 186 8 = true :=
    Fixed.scan_join (a := 186) (b := 4) (c := 4) r186 r190
  have h12 : block 186 12 = true :=
    Fixed.scan_join (a := 186) (b := 8) (c := 4) h8 r194
  have h16 : block 186 16 = true :=
    Fixed.scan_join (a := 186) (b := 12) (c := 4) h12 r198
  have h20 : block 186 20 = true :=
    Fixed.scan_join (a := 186) (b := 16) (c := 4) h16 r202
  have h24 : block 186 24 = true :=
    Fixed.scan_join (a := 186) (b := 20) (c := 4) h20 r206
  have h28 : block 186 28 = true :=
    Fixed.scan_join (a := 186) (b := 24) (c := 4) h24 r210
  have h30 : block 186 30 = true :=
    Fixed.scan_join (a := 186) (b := 28) (c := 2) h28 r214
  exact h30

end Erdos1045.SecantMatrix.Root108
