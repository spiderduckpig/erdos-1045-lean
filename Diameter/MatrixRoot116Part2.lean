module

public import Diameter.MatrixRoot116Mid
import Diameter.BuildAfterStationarySamples120Part01

@[expose] public section

namespace Erdos1045.SecantMatrix.Root116

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r163 : block 163 5 = true := by decide +kernel

private theorem r168 : block 168 5 = true := by decide +kernel

private theorem r173 : block 173 5 = true := by decide +kernel

private theorem r178 : block 178 4 = true := by decide +kernel

private theorem r182 : block 182 4 = true := by decide +kernel

private theorem r186 : block 186 4 = true := by decide +kernel

private theorem r190 : block 190 4 = true := by decide +kernel

private theorem r194 : block 194 4 = true := by decide +kernel

theorem part2 : block 163 35 = true := by
  have h10 : block 163 10 = true :=
    Fixed.scan_join (a := 163) (b := 5) (c := 5) r163 r168
  have h15 : block 163 15 = true :=
    Fixed.scan_join (a := 163) (b := 10) (c := 5) h10 r173
  have h19 : block 163 19 = true :=
    Fixed.scan_join (a := 163) (b := 15) (c := 4) h15 r178
  have h23 : block 163 23 = true :=
    Fixed.scan_join (a := 163) (b := 19) (c := 4) h19 r182
  have h27 : block 163 27 = true :=
    Fixed.scan_join (a := 163) (b := 23) (c := 4) h23 r186
  have h31 : block 163 31 = true :=
    Fixed.scan_join (a := 163) (b := 27) (c := 4) h27 r190
  have h35 : block 163 35 = true :=
    Fixed.scan_join (a := 163) (b := 31) (c := 4) h31 r194
  exact h35

end Erdos1045.SecantMatrix.Root116
