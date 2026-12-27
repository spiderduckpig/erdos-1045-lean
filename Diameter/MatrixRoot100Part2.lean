module

public import Diameter.MatrixRoot100Mid
import Diameter.BuildAfterSecantBoxes22Part01

@[expose] public section

namespace Erdos1045.SecantMatrix.Root100

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r142 : block 142 6 = true := by decide +kernel

private theorem r148 : block 148 5 = true := by decide +kernel

private theorem r153 : block 153 5 = true := by decide +kernel

private theorem r158 : block 158 5 = true := by decide +kernel

private theorem r163 : block 163 5 = true := by decide +kernel

private theorem r168 : block 168 5 = true := by decide +kernel

theorem part2 : block 142 31 = true := by
  have h11 : block 142 11 = true :=
    Fixed.scan_join (a := 142) (b := 6) (c := 5) r142 r148
  have h16 : block 142 16 = true :=
    Fixed.scan_join (a := 142) (b := 11) (c := 5) h11 r153
  have h21 : block 142 21 = true :=
    Fixed.scan_join (a := 142) (b := 16) (c := 5) h16 r158
  have h26 : block 142 26 = true :=
    Fixed.scan_join (a := 142) (b := 21) (c := 5) h21 r163
  have h31 : block 142 31 = true :=
    Fixed.scan_join (a := 142) (b := 26) (c := 5) h26 r168
  exact h31

end Erdos1045.SecantMatrix.Root100
