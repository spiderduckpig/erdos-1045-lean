module

public import Diameter.MatrixRoot16Input
import Diameter.BuildGroup0276

@[expose] public section

namespace Erdos1045.SecantMatrix.Root16

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 12000 in
theorem rows22 : checkRows 22 5 = true := by
  have u22 : checkRows 22 2 = true := by decide +kernel
  have u24 : checkRows 24 3 = true := by decide +kernel
  have v5 : checkRows 22 5 = true :=
    Fixed.scan_join (a := 22) (b := 2) (c := 3) u22 u24
  exact v5

end Erdos1045.SecantMatrix.Root16
