module

public import Diameter.MatrixRoot110Part0
public import Diameter.MatrixRoot110Part1
import Diameter.BuildAfterMatrixLoser24Proof

@[expose] public section

namespace Erdos1045.SecantMatrix.Root110

theorem first : block 0 158 = true := by
  have h158 : block 0 158 = true :=
    Fixed.scan_join (a := 0) (b := 109) (c := 49) part0 part1
  exact h158

end Erdos1045.SecantMatrix.Root110
