module

public import Diameter.MatrixRoot100Part0
public import Diameter.MatrixRoot100Part1
import Diameter.BuildAfterRegularNegative20

@[expose] public section

namespace Erdos1045.SecantMatrix.Root100

theorem first : block 0 142 = true := by
  have h142 : block 0 142 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 41) part0 part1
  exact h142

end Erdos1045.SecantMatrix.Root100
