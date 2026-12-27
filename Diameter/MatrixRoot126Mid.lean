module

public import Diameter.MatrixRoot126Part0
public import Diameter.MatrixRoot126Part1
import Diameter.BuildAfterMatrixLoser32Proof

@[expose] public section

namespace Erdos1045.SecantMatrix.Root126

theorem first : block 0 182 = true := by
  have h182 : block 0 182 = true :=
    Fixed.scan_join (a := 0) (b := 130) (c := 52) part0 part1
  exact h182

end Erdos1045.SecantMatrix.Root126
