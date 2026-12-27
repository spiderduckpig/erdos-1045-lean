module

public import Diameter.MatrixRoot120Part0
public import Diameter.MatrixRoot120Part1
import Diameter.BuildAfterStationarySelected122

@[expose] public section

namespace Erdos1045.SecantMatrix.Root120

theorem first : block 0 173 = true := by
  have h173 : block 0 173 = true :=
    Fixed.scan_join (a := 0) (b := 123) (c := 50) part0 part1
  exact h173

end Erdos1045.SecantMatrix.Root120
