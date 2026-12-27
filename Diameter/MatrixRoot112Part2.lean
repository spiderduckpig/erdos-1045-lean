module

public import Diameter.MatrixRoot112Mid
import Diameter.BuildAfterSecantGap24

@[expose] public section

namespace Erdos1045.SecantMatrix.Root112

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r158 : block 158 5 = true := by decide +kernel

private theorem r163 : block 163 5 = true := by decide +kernel

private theorem r168 : block 168 5 = true := by decide +kernel

private theorem r173 : block 173 5 = true := by decide +kernel

private theorem r178 : block 178 4 = true := by decide +kernel

private theorem r182 : block 182 4 = true := by decide +kernel

private theorem r186 : block 186 4 = true := by decide +kernel

private theorem r190 : block 190 4 = true := by decide +kernel

theorem part2 : block 158 36 = true := by
  have h10 : block 158 10 = true :=
    Fixed.scan_join (a := 158) (b := 5) (c := 5) r158 r163
  have h15 : block 158 15 = true :=
    Fixed.scan_join (a := 158) (b := 10) (c := 5) h10 r168
  have h20 : block 158 20 = true :=
    Fixed.scan_join (a := 158) (b := 15) (c := 5) h15 r173
  have h24 : block 158 24 = true :=
    Fixed.scan_join (a := 158) (b := 20) (c := 4) h20 r178
  have h28 : block 158 28 = true :=
    Fixed.scan_join (a := 158) (b := 24) (c := 4) h24 r182
  have h32 : block 158 32 = true :=
    Fixed.scan_join (a := 158) (b := 28) (c := 4) h28 r186
  have h36 : block 158 36 = true :=
    Fixed.scan_join (a := 158) (b := 32) (c := 4) h32 r190
  exact h36

end Erdos1045.SecantMatrix.Root112
