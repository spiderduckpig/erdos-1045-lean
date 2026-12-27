module

public import Diameter.MatrixRoot62Part0
public import Diameter.MatrixRoot62Part1
import Diameter.BuildAfterFourierFilterFrame

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

theorem first : block 0 82 = true := by
  have h82 : block 0 82 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 24) part0 part1
  exact h82

end Erdos1045.SecantMatrix.Root62
