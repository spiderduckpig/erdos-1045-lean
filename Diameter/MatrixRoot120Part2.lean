module

public import Diameter.MatrixRoot120Mid
import Diameter.BuildAfterStationarySamples124MidPart01

@[expose] public section

namespace Erdos1045.SecantMatrix.Root120

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r173 : block 173 5 = true := by decide +kernel

private theorem r178 : block 178 4 = true := by decide +kernel

private theorem r182 : block 182 4 = true := by decide +kernel

private theorem r186 : block 186 4 = true := by decide +kernel

private theorem r190 : block 190 4 = true := by decide +kernel

private theorem r194 : block 194 4 = true := by decide +kernel

private theorem r198 : block 198 4 = true := by decide +kernel

private theorem r202 : block 202 4 = true := by decide +kernel

private theorem r206 : block 206 4 = true := by decide +kernel

theorem part2 : block 173 37 = true := by
  have h9 : block 173 9 = true :=
    Fixed.scan_join (a := 173) (b := 5) (c := 4) r173 r178
  have h13 : block 173 13 = true :=
    Fixed.scan_join (a := 173) (b := 9) (c := 4) h9 r182
  have h17 : block 173 17 = true :=
    Fixed.scan_join (a := 173) (b := 13) (c := 4) h13 r186
  have h21 : block 173 21 = true :=
    Fixed.scan_join (a := 173) (b := 17) (c := 4) h17 r190
  have h25 : block 173 25 = true :=
    Fixed.scan_join (a := 173) (b := 21) (c := 4) h21 r194
  have h29 : block 173 29 = true :=
    Fixed.scan_join (a := 173) (b := 25) (c := 4) h25 r198
  have h33 : block 173 33 = true :=
    Fixed.scan_join (a := 173) (b := 29) (c := 4) h29 r202
  have h37 : block 173 37 = true :=
    Fixed.scan_join (a := 173) (b := 33) (c := 4) h33 r206
  exact h37

end Erdos1045.SecantMatrix.Root120
