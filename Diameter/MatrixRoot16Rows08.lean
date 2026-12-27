module

public import Diameter.MatrixRoot16Input
import Diameter.BuildGroup0300

@[expose] public section

namespace Erdos1045.SecantMatrix.Root16

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 12000 in
theorem rows8 : checkRows 8 8 = true := by
  have u8 : checkRows 8 4 = true := by decide +kernel
  have u12 : checkRows 12 4 = true := by decide +kernel
  have v8 : checkRows 8 8 = true :=
    Fixed.scan_join (a := 8) (b := 4) (c := 4) u8 u12
  exact v8

end Erdos1045.SecantMatrix.Root16
