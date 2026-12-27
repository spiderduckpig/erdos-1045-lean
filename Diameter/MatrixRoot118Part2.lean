module

public import Diameter.MatrixRoot118Mid
import Diameter.BuildGroup0336

@[expose] public section

namespace Erdos1045.SecantMatrix.Root118

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r168 : block 168 2 = true := by decide +kernel

private theorem r170 : block 170 2 = true := by decide +kernel

private theorem r172 : block 172 2 = true := by decide +kernel

private theorem r174 : block 174 2 = true := by decide +kernel

private theorem r176 : block 176 2 = true := by decide +kernel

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

theorem part2 : block 168 34 = true := by
  have h4 : block 168 4 = true :=
    Fixed.scan_join (a := 168) (b := 2) (c := 2) r168 r170
  have h6 : block 168 6 = true :=
    Fixed.scan_join (a := 168) (b := 4) (c := 2) h4 r172
  have h8 : block 168 8 = true :=
    Fixed.scan_join (a := 168) (b := 6) (c := 2) h6 r174
  have h10 : block 168 10 = true :=
    Fixed.scan_join (a := 168) (b := 8) (c := 2) h8 r176
  have h12 : block 168 12 = true :=
    Fixed.scan_join (a := 168) (b := 10) (c := 2) h10 r178
  have h14 : block 168 14 = true :=
    Fixed.scan_join (a := 168) (b := 12) (c := 2) h12 r180
  have h16 : block 168 16 = true :=
    Fixed.scan_join (a := 168) (b := 14) (c := 2) h14 r182
  have h18 : block 168 18 = true :=
    Fixed.scan_join (a := 168) (b := 16) (c := 2) h16 r184
  have h20 : block 168 20 = true :=
    Fixed.scan_join (a := 168) (b := 18) (c := 2) h18 r186
  have h22 : block 168 22 = true :=
    Fixed.scan_join (a := 168) (b := 20) (c := 2) h20 r188
  have h24 : block 168 24 = true :=
    Fixed.scan_join (a := 168) (b := 22) (c := 2) h22 r190
  have h26 : block 168 26 = true :=
    Fixed.scan_join (a := 168) (b := 24) (c := 2) h24 r192
  have h28 : block 168 28 = true :=
    Fixed.scan_join (a := 168) (b := 26) (c := 2) h26 r194
  have h30 : block 168 30 = true :=
    Fixed.scan_join (a := 168) (b := 28) (c := 2) h28 r196
  have h32 : block 168 32 = true :=
    Fixed.scan_join (a := 168) (b := 30) (c := 2) h30 r198
  have h34 : block 168 34 = true :=
    Fixed.scan_join (a := 168) (b := 32) (c := 2) h32 r200
  exact h34

end Erdos1045.SecantMatrix.Root118
