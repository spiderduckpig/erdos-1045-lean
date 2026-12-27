module

public import Diameter.MatrixRoot126Mid
import Diameter.BuildGroup0296

@[expose] public section

namespace Erdos1045.SecantMatrix.Root126

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r182 : block 182 2 = true := by decide +kernel

private theorem r184 : block 184 2 = true := by decide +kernel

private theorem r186 : block 186 2 = true := by decide +kernel

private theorem r188 : block 188 2 = true := by decide +kernel

private theorem r190 : block 190 2 = true := by decide +kernel

private theorem r192 : block 192 2 = true := by decide +kernel

private theorem r194 : block 194 2 = true := by decide +kernel

private theorem r196 : block 196 2 = true := by decide +kernel

private theorem r198 : block 198 2 = true := by decide +kernel

private theorem r200 : block 200 2 = true := by decide +kernel

private theorem r202 : block 202 2 = true := by decide +kernel

private theorem r204 : block 204 2 = true := by decide +kernel

private theorem r206 : block 206 2 = true := by decide +kernel

private theorem r208 : block 208 2 = true := by decide +kernel

private theorem r210 : block 210 2 = true := by decide +kernel

private theorem r212 : block 212 2 = true := by decide +kernel

private theorem r214 : block 214 2 = true := by decide +kernel

private theorem r216 : block 216 2 = true := by decide +kernel

private theorem r218 : block 218 2 = true := by decide +kernel

private theorem r220 : block 220 2 = true := by decide +kernel

theorem part2 : block 182 40 = true := by
  have h4 : block 182 4 = true :=
    Fixed.scan_join (a := 182) (b := 2) (c := 2) r182 r184
  have h6 : block 182 6 = true :=
    Fixed.scan_join (a := 182) (b := 4) (c := 2) h4 r186
  have h8 : block 182 8 = true :=
    Fixed.scan_join (a := 182) (b := 6) (c := 2) h6 r188
  have h10 : block 182 10 = true :=
    Fixed.scan_join (a := 182) (b := 8) (c := 2) h8 r190
  have h12 : block 182 12 = true :=
    Fixed.scan_join (a := 182) (b := 10) (c := 2) h10 r192
  have h14 : block 182 14 = true :=
    Fixed.scan_join (a := 182) (b := 12) (c := 2) h12 r194
  have h16 : block 182 16 = true :=
    Fixed.scan_join (a := 182) (b := 14) (c := 2) h14 r196
  have h18 : block 182 18 = true :=
    Fixed.scan_join (a := 182) (b := 16) (c := 2) h16 r198
  have h20 : block 182 20 = true :=
    Fixed.scan_join (a := 182) (b := 18) (c := 2) h18 r200
  have h22 : block 182 22 = true :=
    Fixed.scan_join (a := 182) (b := 20) (c := 2) h20 r202
  have h24 : block 182 24 = true :=
    Fixed.scan_join (a := 182) (b := 22) (c := 2) h22 r204
  have h26 : block 182 26 = true :=
    Fixed.scan_join (a := 182) (b := 24) (c := 2) h24 r206
  have h28 : block 182 28 = true :=
    Fixed.scan_join (a := 182) (b := 26) (c := 2) h26 r208
  have h30 : block 182 30 = true :=
    Fixed.scan_join (a := 182) (b := 28) (c := 2) h28 r210
  have h32 : block 182 32 = true :=
    Fixed.scan_join (a := 182) (b := 30) (c := 2) h30 r212
  have h34 : block 182 34 = true :=
    Fixed.scan_join (a := 182) (b := 32) (c := 2) h32 r214
  have h36 : block 182 36 = true :=
    Fixed.scan_join (a := 182) (b := 34) (c := 2) h34 r216
  have h38 : block 182 38 = true :=
    Fixed.scan_join (a := 182) (b := 36) (c := 2) h36 r218
  have h40 : block 182 40 = true :=
    Fixed.scan_join (a := 182) (b := 38) (c := 2) h38 r220
  exact h40

end Erdos1045.SecantMatrix.Root126
