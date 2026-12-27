module

public import Diameter.MatrixRoot16Input
import Diameter.BuildGroup0263

@[expose] public section

namespace Erdos1045.SecantMatrix.Root16

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 12000 in
theorem rows27 : checkRows 27 5 = true := by
  have u27 : checkRows 27 3 = true := by decide +kernel
  have u30 : checkRows 30 2 = true := by decide +kernel
  have v5 : checkRows 27 5 = true :=
    Fixed.scan_join (a := 27) (b := 3) (c := 2) u27 u30
  exact v5

end Erdos1045.SecantMatrix.Root16
