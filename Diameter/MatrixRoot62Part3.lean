module

public import Diameter.MatrixRoot62Mid
import Diameter.BuildGroup0374

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r101 : block 101 3 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 4 = true := by decide +kernel

private theorem r112 : block 112 4 = true := by decide +kernel

private theorem r116 : block 116 4 = true := by decide +kernel

private theorem r120 : block 120 4 = true := by decide +kernel

theorem part3 : block 101 23 = true := by
  have h7 : block 101 7 = true :=
    Fixed.scan_join (a := 101) (b := 3) (c := 4) r101 r104
  have h11 : block 101 11 = true :=
    Fixed.scan_join (a := 101) (b := 7) (c := 4) h7 r108
  have h15 : block 101 15 = true :=
    Fixed.scan_join (a := 101) (b := 11) (c := 4) h11 r112
  have h19 : block 101 19 = true :=
    Fixed.scan_join (a := 101) (b := 15) (c := 4) h15 r116
  have h23 : block 101 23 = true :=
    Fixed.scan_join (a := 101) (b := 19) (c := 4) h19 r120
  exact h23

end Erdos1045.SecantMatrix.Root62
