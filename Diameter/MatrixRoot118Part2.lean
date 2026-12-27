module

public import Diameter.MatrixRoot118Mid
import Diameter.BuildAfterMatrixSector28

@[expose] public section

namespace Erdos1045.SecantMatrix.Root118

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r168 : block 168 5 = true := by decide +kernel

private theorem r173 : block 173 5 = true := by decide +kernel

private theorem r178 : block 178 4 = true := by decide +kernel

private theorem r182 : block 182 4 = true := by decide +kernel

private theorem r186 : block 186 4 = true := by decide +kernel

private theorem r190 : block 190 4 = true := by decide +kernel

private theorem r194 : block 194 4 = true := by decide +kernel

private theorem r198 : block 198 4 = true := by decide +kernel

theorem part2 : block 168 34 = true := by
  have h10 : block 168 10 = true :=
    Fixed.scan_join (a := 168) (b := 5) (c := 5) r168 r173
  have h14 : block 168 14 = true :=
    Fixed.scan_join (a := 168) (b := 10) (c := 4) h10 r178
  have h18 : block 168 18 = true :=
    Fixed.scan_join (a := 168) (b := 14) (c := 4) h14 r182
  have h22 : block 168 22 = true :=
    Fixed.scan_join (a := 168) (b := 18) (c := 4) h18 r186
  have h26 : block 168 26 = true :=
    Fixed.scan_join (a := 168) (b := 22) (c := 4) h22 r190
  have h30 : block 168 30 = true :=
    Fixed.scan_join (a := 168) (b := 26) (c := 4) h26 r194
  have h34 : block 168 34 = true :=
    Fixed.scan_join (a := 168) (b := 30) (c := 4) h30 r198
  exact h34

end Erdos1045.SecantMatrix.Root118
