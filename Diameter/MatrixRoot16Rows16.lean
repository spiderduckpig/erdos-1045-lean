module

public import Diameter.MatrixRoot16Input
import Diameter.BuildGroup0275

@[expose] public section

namespace Erdos1045.SecantMatrix.Root16

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 12000 in
theorem rows16 : checkRows 16 6 = true := by
  have u16 : checkRows 16 4 = true := by decide +kernel
  have u20 : checkRows 20 2 = true := by decide +kernel
  have v6 : checkRows 16 6 = true :=
    Fixed.scan_join (a := 16) (b := 4) (c := 2) u16 u20
  exact v6

end Erdos1045.SecantMatrix.Root16
