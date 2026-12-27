module

public import Diameter.MatrixRoot104Mid
import Diameter.BuildAfterMatrixLoser22Group2

@[expose] public section

namespace Erdos1045.SecantMatrix.Root104

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r148 : block 148 5 = true := by decide +kernel

private theorem r153 : block 153 5 = true := by decide +kernel

private theorem r158 : block 158 5 = true := by decide +kernel

private theorem r163 : block 163 5 = true := by decide +kernel

private theorem r168 : block 168 5 = true := by decide +kernel

private theorem r173 : block 173 5 = true := by decide +kernel

private theorem r178 : block 178 4 = true := by decide +kernel

theorem part2 : block 148 34 = true := by
  have h10 : block 148 10 = true :=
    Fixed.scan_join (a := 148) (b := 5) (c := 5) r148 r153
  have h15 : block 148 15 = true :=
    Fixed.scan_join (a := 148) (b := 10) (c := 5) h10 r158
  have h20 : block 148 20 = true :=
    Fixed.scan_join (a := 148) (b := 15) (c := 5) h15 r163
  have h25 : block 148 25 = true :=
    Fixed.scan_join (a := 148) (b := 20) (c := 5) h20 r168
  have h30 : block 148 30 = true :=
    Fixed.scan_join (a := 148) (b := 25) (c := 5) h25 r173
  have h34 : block 148 34 = true :=
    Fixed.scan_join (a := 148) (b := 30) (c := 4) h30 r178
  exact h34

end Erdos1045.SecantMatrix.Root104
