module

public import Diameter.MatrixRoot98Input
import Diameter.MatrixRoot98Part0

@[expose] public section

namespace Erdos1045.SecantMatrix.Root98

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

private theorem r190 : block 190 4 = true := by decide +kernel

private theorem r194 : block 194 2 = true := by decide +kernel

theorem part1 : block 142 54 = true := by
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
  have h36 : block 142 36 = true :=
    Fixed.scan_join (a := 142) (b := 31) (c := 5) h31 r173
  have h40 : block 142 40 = true :=
    Fixed.scan_join (a := 142) (b := 36) (c := 4) h36 r178
  have h44 : block 142 44 = true :=
    Fixed.scan_join (a := 142) (b := 40) (c := 4) h40 r182
  have h48 : block 142 48 = true :=
    Fixed.scan_join (a := 142) (b := 44) (c := 4) h44 r186
  have h52 : block 142 52 = true :=
    Fixed.scan_join (a := 142) (b := 48) (c := 4) h48 r190
  have h54 : block 142 54 = true :=
    Fixed.scan_join (a := 142) (b := 52) (c := 2) h52 r194
  exact h54

end Erdos1045.SecantMatrix.Root98
