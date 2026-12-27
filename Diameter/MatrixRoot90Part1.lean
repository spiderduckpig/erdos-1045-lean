module

public import Diameter.MatrixRoot90Input
import Diameter.MatrixRoot90Part0
import Diameter.BuildAfterSecantBoxes20Part01

@[expose] public section

namespace Erdos1045.SecantMatrix.Root90

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r130 : block 130 6 = true := by decide +kernel

private theorem r136 : block 136 6 = true := by decide +kernel

private theorem r142 : block 142 6 = true := by decide +kernel

private theorem r148 : block 148 5 = true := by decide +kernel

private theorem r153 : block 153 5 = true := by decide +kernel

private theorem r158 : block 158 5 = true := by decide +kernel

private theorem r163 : block 163 5 = true := by decide +kernel

private theorem r168 : block 168 5 = true := by decide +kernel

private theorem r173 : block 173 5 = true := by decide +kernel

private theorem r178 : block 178 2 = true := by decide +kernel

theorem part1 : block 130 50 = true := by
  have h12 : block 130 12 = true :=
    Fixed.scan_join (a := 130) (b := 6) (c := 6) r130 r136
  have h18 : block 130 18 = true :=
    Fixed.scan_join (a := 130) (b := 12) (c := 6) h12 r142
  have h23 : block 130 23 = true :=
    Fixed.scan_join (a := 130) (b := 18) (c := 5) h18 r148
  have h28 : block 130 28 = true :=
    Fixed.scan_join (a := 130) (b := 23) (c := 5) h23 r153
  have h33 : block 130 33 = true :=
    Fixed.scan_join (a := 130) (b := 28) (c := 5) h28 r158
  have h38 : block 130 38 = true :=
    Fixed.scan_join (a := 130) (b := 33) (c := 5) h33 r163
  have h43 : block 130 43 = true :=
    Fixed.scan_join (a := 130) (b := 38) (c := 5) h38 r168
  have h48 : block 130 48 = true :=
    Fixed.scan_join (a := 130) (b := 43) (c := 5) h43 r173
  have h50 : block 130 50 = true :=
    Fixed.scan_join (a := 130) (b := 48) (c := 2) h48 r178
  exact h50

end Erdos1045.SecantMatrix.Root90
