module

public import Diameter.MatrixRoot96Input
import Diameter.MatrixRoot96Part0

@[expose] public section

namespace Erdos1045.SecantMatrix.Root96

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r136 : block 136 6 = true := by decide +kernel

private theorem r142 : block 142 6 = true := by decide +kernel

private theorem r148 : block 148 5 = true := by decide +kernel

private theorem r153 : block 153 5 = true := by decide +kernel

private theorem r158 : block 158 5 = true := by decide +kernel

private theorem r163 : block 163 5 = true := by decide +kernel

private theorem r168 : block 168 5 = true := by decide +kernel

private theorem r173 : block 173 5 = true := by decide +kernel

private theorem r178 : block 178 4 = true := by decide +kernel

private theorem r182 : block 182 4 = true := by decide +kernel

private theorem r186 : block 186 4 = true := by decide +kernel

private theorem r190 : block 190 2 = true := by decide +kernel

theorem part1 : block 136 56 = true := by
  have h12 : block 136 12 = true :=
    Fixed.scan_join (a := 136) (b := 6) (c := 6) r136 r142
  have h17 : block 136 17 = true :=
    Fixed.scan_join (a := 136) (b := 12) (c := 5) h12 r148
  have h22 : block 136 22 = true :=
    Fixed.scan_join (a := 136) (b := 17) (c := 5) h17 r153
  have h27 : block 136 27 = true :=
    Fixed.scan_join (a := 136) (b := 22) (c := 5) h22 r158
  have h32 : block 136 32 = true :=
    Fixed.scan_join (a := 136) (b := 27) (c := 5) h27 r163
  have h37 : block 136 37 = true :=
    Fixed.scan_join (a := 136) (b := 32) (c := 5) h32 r168
  have h42 : block 136 42 = true :=
    Fixed.scan_join (a := 136) (b := 37) (c := 5) h37 r173
  have h46 : block 136 46 = true :=
    Fixed.scan_join (a := 136) (b := 42) (c := 4) h42 r178
  have h50 : block 136 50 = true :=
    Fixed.scan_join (a := 136) (b := 46) (c := 4) h46 r182
  have h54 : block 136 54 = true :=
    Fixed.scan_join (a := 136) (b := 50) (c := 4) h50 r186
  have h56 : block 136 56 = true :=
    Fixed.scan_join (a := 136) (b := 54) (c := 2) h54 r190
  exact h56

end Erdos1045.SecantMatrix.Root96
