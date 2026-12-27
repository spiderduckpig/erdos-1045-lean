module

public import Diameter.MatrixRoot116Part0
public import Diameter.MatrixRoot116Part1
import Diameter.BuildAfterMatrixLoser26

@[expose] public section

namespace Erdos1045.SecantMatrix.Root116

theorem first : block 0 163 = true := by
  have h163 : block 0 163 = true :=
    Fixed.scan_join (a := 0) (b := 116) (c := 47) part0 part1
  exact h163

end Erdos1045.SecantMatrix.Root116
