module

public import Diameter.MatrixRoot124Mid
import Diameter.BuildAfterStationarySamples126

@[expose] public section

namespace Erdos1045.SecantMatrix.Root124

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r178 : block 178 4 = true := by decide +kernel

private theorem r182 : block 182 4 = true := by decide +kernel

private theorem r186 : block 186 4 = true := by decide +kernel

private theorem r190 : block 190 4 = true := by decide +kernel

private theorem r194 : block 194 4 = true := by decide +kernel

private theorem r198 : block 198 4 = true := by decide +kernel

private theorem r202 : block 202 4 = true := by decide +kernel

private theorem r206 : block 206 4 = true := by decide +kernel

private theorem r210 : block 210 4 = true := by decide +kernel

theorem part2 : block 178 36 = true := by
  have h8 : block 178 8 = true :=
    Fixed.scan_join (a := 178) (b := 4) (c := 4) r178 r182
  have h12 : block 178 12 = true :=
    Fixed.scan_join (a := 178) (b := 8) (c := 4) h8 r186
  have h16 : block 178 16 = true :=
    Fixed.scan_join (a := 178) (b := 12) (c := 4) h12 r190
  have h20 : block 178 20 = true :=
    Fixed.scan_join (a := 178) (b := 16) (c := 4) h16 r194
  have h24 : block 178 24 = true :=
    Fixed.scan_join (a := 178) (b := 20) (c := 4) h20 r198
  have h28 : block 178 28 = true :=
    Fixed.scan_join (a := 178) (b := 24) (c := 4) h24 r202
  have h32 : block 178 32 = true :=
    Fixed.scan_join (a := 178) (b := 28) (c := 4) h28 r206
  have h36 : block 178 36 = true :=
    Fixed.scan_join (a := 178) (b := 32) (c := 4) h32 r210
  exact h36

end Erdos1045.SecantMatrix.Root124
