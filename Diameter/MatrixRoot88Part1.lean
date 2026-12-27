module

public import Diameter.MatrixRoot88Input
import Diameter.MatrixRoot88Part0
import Diameter.BuildAfterMatrixLoser18Group6

@[expose] public section

namespace Erdos1045.SecantMatrix.Root88

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r123 : block 123 7 = true := by decide +kernel

private theorem r130 : block 130 6 = true := by decide +kernel

private theorem r136 : block 136 6 = true := by decide +kernel

private theorem r142 : block 142 6 = true := by decide +kernel

private theorem r148 : block 148 5 = true := by decide +kernel

private theorem r153 : block 153 5 = true := by decide +kernel

private theorem r158 : block 158 5 = true := by decide +kernel

private theorem r163 : block 163 5 = true := by decide +kernel

private theorem r168 : block 168 5 = true := by decide +kernel

private theorem r173 : block 173 3 = true := by decide +kernel

theorem part1 : block 123 53 = true := by
  have h13 : block 123 13 = true :=
    Fixed.scan_join (a := 123) (b := 7) (c := 6) r123 r130
  have h19 : block 123 19 = true :=
    Fixed.scan_join (a := 123) (b := 13) (c := 6) h13 r136
  have h25 : block 123 25 = true :=
    Fixed.scan_join (a := 123) (b := 19) (c := 6) h19 r142
  have h30 : block 123 30 = true :=
    Fixed.scan_join (a := 123) (b := 25) (c := 5) h25 r148
  have h35 : block 123 35 = true :=
    Fixed.scan_join (a := 123) (b := 30) (c := 5) h30 r153
  have h40 : block 123 40 = true :=
    Fixed.scan_join (a := 123) (b := 35) (c := 5) h35 r158
  have h45 : block 123 45 = true :=
    Fixed.scan_join (a := 123) (b := 40) (c := 5) h40 r163
  have h50 : block 123 50 = true :=
    Fixed.scan_join (a := 123) (b := 45) (c := 5) h45 r168
  have h53 : block 123 53 = true :=
    Fixed.scan_join (a := 123) (b := 50) (c := 3) h50 r173
  exact h53

end Erdos1045.SecantMatrix.Root88
