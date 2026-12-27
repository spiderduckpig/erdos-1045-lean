module

public import Diameter.MatrixRoot100Mid
import Diameter.BuildGroup0360

@[expose] public section

namespace Erdos1045.SecantMatrix.Root100

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r142 : block 142 3 = true := by decide +kernel

private theorem r145 : block 145 3 = true := by decide +kernel

private theorem r148 : block 148 3 = true := by decide +kernel

private theorem r151 : block 151 3 = true := by decide +kernel

private theorem r154 : block 154 3 = true := by decide +kernel

private theorem r157 : block 157 3 = true := by decide +kernel

private theorem r160 : block 160 3 = true := by decide +kernel

private theorem r163 : block 163 3 = true := by decide +kernel

private theorem r166 : block 166 2 = true := by decide +kernel

private theorem r168 : block 168 2 = true := by decide +kernel

private theorem r170 : block 170 3 = true := by decide +kernel

theorem part2 : block 142 31 = true := by
  have h6 : block 142 6 = true :=
    Fixed.scan_join (a := 142) (b := 3) (c := 3) r142 r145
  have h9 : block 142 9 = true :=
    Fixed.scan_join (a := 142) (b := 6) (c := 3) h6 r148
  have h12 : block 142 12 = true :=
    Fixed.scan_join (a := 142) (b := 9) (c := 3) h9 r151
  have h15 : block 142 15 = true :=
    Fixed.scan_join (a := 142) (b := 12) (c := 3) h12 r154
  have h18 : block 142 18 = true :=
    Fixed.scan_join (a := 142) (b := 15) (c := 3) h15 r157
  have h21 : block 142 21 = true :=
    Fixed.scan_join (a := 142) (b := 18) (c := 3) h18 r160
  have h24 : block 142 24 = true :=
    Fixed.scan_join (a := 142) (b := 21) (c := 3) h21 r163
  have h26 : block 142 26 = true :=
    Fixed.scan_join (a := 142) (b := 24) (c := 2) h24 r166
  have h28 : block 142 28 = true :=
    Fixed.scan_join (a := 142) (b := 26) (c := 2) h26 r168
  have h31 : block 142 31 = true :=
    Fixed.scan_join (a := 142) (b := 28) (c := 3) h28 r170
  exact h31

end Erdos1045.SecantMatrix.Root100
