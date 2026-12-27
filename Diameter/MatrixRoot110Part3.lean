module

public import Diameter.MatrixRoot110Mid
import Diameter.BuildGroup0300

@[expose] public section

namespace Erdos1045.SecantMatrix.Root110

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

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

theorem part3 : block 190 30 = true := by
  have h4 : block 190 4 = true :=
    Fixed.scan_join (a := 190) (b := 2) (c := 2) r190 r192
  have h6 : block 190 6 = true :=
    Fixed.scan_join (a := 190) (b := 4) (c := 2) h4 r194
  have h8 : block 190 8 = true :=
    Fixed.scan_join (a := 190) (b := 6) (c := 2) h6 r196
  have h10 : block 190 10 = true :=
    Fixed.scan_join (a := 190) (b := 8) (c := 2) h8 r198
  have h12 : block 190 12 = true :=
    Fixed.scan_join (a := 190) (b := 10) (c := 2) h10 r200
  have h14 : block 190 14 = true :=
    Fixed.scan_join (a := 190) (b := 12) (c := 2) h12 r202
  have h16 : block 190 16 = true :=
    Fixed.scan_join (a := 190) (b := 14) (c := 2) h14 r204
  have h18 : block 190 18 = true :=
    Fixed.scan_join (a := 190) (b := 16) (c := 2) h16 r206
  have h20 : block 190 20 = true :=
    Fixed.scan_join (a := 190) (b := 18) (c := 2) h18 r208
  have h22 : block 190 22 = true :=
    Fixed.scan_join (a := 190) (b := 20) (c := 2) h20 r210
  have h24 : block 190 24 = true :=
    Fixed.scan_join (a := 190) (b := 22) (c := 2) h22 r212
  have h26 : block 190 26 = true :=
    Fixed.scan_join (a := 190) (b := 24) (c := 2) h24 r214
  have h28 : block 190 28 = true :=
    Fixed.scan_join (a := 190) (b := 26) (c := 2) h26 r216
  have h30 : block 190 30 = true :=
    Fixed.scan_join (a := 190) (b := 28) (c := 2) h28 r218
  exact h30

end Erdos1045.SecantMatrix.Root110
