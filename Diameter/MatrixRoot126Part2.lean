module

public import Diameter.MatrixRoot126Mid
import Diameter.BuildAfterMatrixLoser32Group0

@[expose] public section

namespace Erdos1045.SecantMatrix.Root126

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r182 : block 182 4 = true := by decide +kernel

private theorem r186 : block 186 4 = true := by decide +kernel

private theorem r190 : block 190 4 = true := by decide +kernel

private theorem r194 : block 194 4 = true := by decide +kernel

private theorem r198 : block 198 4 = true := by decide +kernel

private theorem r202 : block 202 4 = true := by decide +kernel

private theorem r206 : block 206 4 = true := by decide +kernel

private theorem r210 : block 210 4 = true := by decide +kernel

private theorem r214 : block 214 4 = true := by decide +kernel

private theorem r218 : block 218 4 = true := by decide +kernel

theorem part2 : block 182 40 = true := by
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
  have h28 : block 182 28 = true :=
    Fixed.scan_join (a := 182) (b := 24) (c := 4) h24 r206
  have h32 : block 182 32 = true :=
    Fixed.scan_join (a := 182) (b := 28) (c := 4) h28 r210
  have h36 : block 182 36 = true :=
    Fixed.scan_join (a := 182) (b := 32) (c := 4) h32 r214
  have h40 : block 182 40 = true :=
    Fixed.scan_join (a := 182) (b := 36) (c := 4) h36 r218
  exact h40

end Erdos1045.SecantMatrix.Root126
