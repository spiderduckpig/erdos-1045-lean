module

public import Diameter.MatrixRoot104Mid
import Diameter.MatrixRoot104Part2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root104

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r182 : block 182 4 = true := by decide +kernel

private theorem r186 : block 186 4 = true := by decide +kernel

private theorem r190 : block 190 4 = true := by decide +kernel

private theorem r194 : block 194 4 = true := by decide +kernel

private theorem r198 : block 198 4 = true := by decide +kernel

private theorem r202 : block 202 4 = true := by decide +kernel

private theorem r206 : block 206 2 = true := by decide +kernel

theorem part3 : block 182 26 = true := by
  have h8 : block 182 8 = true :=
    Fixed.scan_join (a := 182) (b := 4) (c := 4) r182 r186
  have h12 : block 182 12 = true :=
    Fixed.scan_join (a := 182) (b := 8) (c := 4) h8 r190
  have h16 : block 182 16 = true :=
    Fixed.scan_join (a := 182) (b := 12) (c := 4) h12 r194
  have h20 : block 182 20 = true :=
    Fixed.scan_join (a := 182) (b := 16) (c := 4) h16 r198
  have h24 : block 182 24 = true :=
    Fixed.scan_join (a := 182) (b := 20) (c := 4) h20 r202
  have h26 : block 182 26 = true :=
    Fixed.scan_join (a := 182) (b := 24) (c := 2) h24 r206
  exact h26

end Erdos1045.SecantMatrix.Root104
