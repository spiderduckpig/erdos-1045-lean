module

public import Diameter.MatrixRoot106Mid
import Diameter.BuildAfterMatrixLoser22Group4

@[expose] public section

namespace Erdos1045.SecantMatrix.Root106

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r153 : block 153 5 = true := by decide +kernel

private theorem r158 : block 158 5 = true := by decide +kernel

private theorem r163 : block 163 5 = true := by decide +kernel

private theorem r168 : block 168 5 = true := by decide +kernel

private theorem r173 : block 173 5 = true := by decide +kernel

private theorem r178 : block 178 4 = true := by decide +kernel

private theorem r182 : block 182 4 = true := by decide +kernel

theorem part2 : block 153 33 = true := by
  have h10 : block 153 10 = true :=
    Fixed.scan_join (a := 153) (b := 5) (c := 5) r153 r158
  have h15 : block 153 15 = true :=
    Fixed.scan_join (a := 153) (b := 10) (c := 5) h10 r163
  have h20 : block 153 20 = true :=
    Fixed.scan_join (a := 153) (b := 15) (c := 5) h15 r168
  have h25 : block 153 25 = true :=
    Fixed.scan_join (a := 153) (b := 20) (c := 5) h20 r173
  have h29 : block 153 29 = true :=
    Fixed.scan_join (a := 153) (b := 25) (c := 4) h25 r178
  have h33 : block 153 33 = true :=
    Fixed.scan_join (a := 153) (b := 29) (c := 4) h29 r182
  exact h33

end Erdos1045.SecantMatrix.Root106
