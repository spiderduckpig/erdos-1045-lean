module

public import Diameter.MatrixRoot104Mid
import Diameter.BuildGroup0347

@[expose] public section

namespace Erdos1045.SecantMatrix.Root104

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r148 : block 148 3 = true := by decide +kernel

private theorem r151 : block 151 3 = true := by decide +kernel

private theorem r154 : block 154 3 = true := by decide +kernel

private theorem r157 : block 157 3 = true := by decide +kernel

private theorem r160 : block 160 3 = true := by decide +kernel

private theorem r163 : block 163 3 = true := by decide +kernel

private theorem r166 : block 166 2 = true := by decide +kernel

private theorem r168 : block 168 2 = true := by decide +kernel

private theorem r170 : block 170 2 = true := by decide +kernel

private theorem r172 : block 172 2 = true := by decide +kernel

private theorem r174 : block 174 2 = true := by decide +kernel

private theorem r176 : block 176 2 = true := by decide +kernel

private theorem r178 : block 178 2 = true := by decide +kernel

private theorem r180 : block 180 2 = true := by decide +kernel

theorem part2 : block 148 34 = true := by
  have h6 : block 148 6 = true :=
    Fixed.scan_join (a := 148) (b := 3) (c := 3) r148 r151
  have h9 : block 148 9 = true :=
    Fixed.scan_join (a := 148) (b := 6) (c := 3) h6 r154
  have h12 : block 148 12 = true :=
    Fixed.scan_join (a := 148) (b := 9) (c := 3) h9 r157
  have h15 : block 148 15 = true :=
    Fixed.scan_join (a := 148) (b := 12) (c := 3) h12 r160
  have h18 : block 148 18 = true :=
    Fixed.scan_join (a := 148) (b := 15) (c := 3) h15 r163
  have h20 : block 148 20 = true :=
    Fixed.scan_join (a := 148) (b := 18) (c := 2) h18 r166
  have h22 : block 148 22 = true :=
    Fixed.scan_join (a := 148) (b := 20) (c := 2) h20 r168
  have h24 : block 148 24 = true :=
    Fixed.scan_join (a := 148) (b := 22) (c := 2) h22 r170
  have h26 : block 148 26 = true :=
    Fixed.scan_join (a := 148) (b := 24) (c := 2) h24 r172
  have h28 : block 148 28 = true :=
    Fixed.scan_join (a := 148) (b := 26) (c := 2) h26 r174
  have h30 : block 148 30 = true :=
    Fixed.scan_join (a := 148) (b := 28) (c := 2) h28 r176
  have h32 : block 148 32 = true :=
    Fixed.scan_join (a := 148) (b := 30) (c := 2) h30 r178
  have h34 : block 148 34 = true :=
    Fixed.scan_join (a := 148) (b := 32) (c := 2) h32 r180
  exact h34

end Erdos1045.SecantMatrix.Root104
