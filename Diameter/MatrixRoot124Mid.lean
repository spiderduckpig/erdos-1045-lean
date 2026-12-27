module

public import Diameter.MatrixRoot124Part0
public import Diameter.MatrixRoot124Part1
import Diameter.BuildAfterSecantFinal30

@[expose] public section

namespace Erdos1045.SecantMatrix.Root124

theorem first : block 0 178 = true := by
  have h178 : block 0 178 = true :=
    Fixed.scan_join (a := 0) (b := 123) (c := 55) part0 part1
  exact h178

end Erdos1045.SecantMatrix.Root124
