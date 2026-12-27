module

public import Diameter.MatrixRoot106Part0
public import Diameter.MatrixRoot106Part1
import Diameter.BuildAfterStationarySelected110

@[expose] public section

namespace Erdos1045.SecantMatrix.Root106

theorem first : block 0 153 = true := by
  have h153 : block 0 153 = true :=
    Fixed.scan_join (a := 0) (b := 109) (c := 44) part0 part1
  exact h153

end Erdos1045.SecantMatrix.Root106
