module

public import Diameter.MatrixRoot124Mid
import Diameter.BuildGroup0304

@[expose] public section

namespace Erdos1045.SecantMatrix.Root124

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r178 : block 178 2 = true := by decide +kernel

private theorem r180 : block 180 2 = true := by decide +kernel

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

theorem part2 : block 178 36 = true := by
  have h4 : block 178 4 = true :=
    Fixed.scan_join (a := 178) (b := 2) (c := 2) r178 r180
  have h6 : block 178 6 = true :=
    Fixed.scan_join (a := 178) (b := 4) (c := 2) h4 r182
  have h8 : block 178 8 = true :=
    Fixed.scan_join (a := 178) (b := 6) (c := 2) h6 r184
  have h10 : block 178 10 = true :=
    Fixed.scan_join (a := 178) (b := 8) (c := 2) h8 r186
  have h12 : block 178 12 = true :=
    Fixed.scan_join (a := 178) (b := 10) (c := 2) h10 r188
  have h14 : block 178 14 = true :=
    Fixed.scan_join (a := 178) (b := 12) (c := 2) h12 r190
  have h16 : block 178 16 = true :=
    Fixed.scan_join (a := 178) (b := 14) (c := 2) h14 r192
  have h18 : block 178 18 = true :=
    Fixed.scan_join (a := 178) (b := 16) (c := 2) h16 r194
  have h20 : block 178 20 = true :=
    Fixed.scan_join (a := 178) (b := 18) (c := 2) h18 r196
  have h22 : block 178 22 = true :=
    Fixed.scan_join (a := 178) (b := 20) (c := 2) h20 r198
  have h24 : block 178 24 = true :=
    Fixed.scan_join (a := 178) (b := 22) (c := 2) h22 r200
  have h26 : block 178 26 = true :=
    Fixed.scan_join (a := 178) (b := 24) (c := 2) h24 r202
  have h28 : block 178 28 = true :=
    Fixed.scan_join (a := 178) (b := 26) (c := 2) h26 r204
  have h30 : block 178 30 = true :=
    Fixed.scan_join (a := 178) (b := 28) (c := 2) h28 r206
  have h32 : block 178 32 = true :=
    Fixed.scan_join (a := 178) (b := 30) (c := 2) h30 r208
  have h34 : block 178 34 = true :=
    Fixed.scan_join (a := 178) (b := 32) (c := 2) h32 r210
  have h36 : block 178 36 = true :=
    Fixed.scan_join (a := 178) (b := 34) (c := 2) h34 r212
  exact h36

end Erdos1045.SecantMatrix.Root124
