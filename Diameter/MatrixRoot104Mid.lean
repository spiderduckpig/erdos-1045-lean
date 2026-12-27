module

public import Diameter.MatrixRoot104Part0
public import Diameter.MatrixRoot104Part1
import Diameter.BuildGroup0338

@[expose] public section

namespace Erdos1045.SecantMatrix.Root104

theorem first : block 0 148 = true := by
  have h148 : block 0 148 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 47) part0 part1
  exact h148

end Erdos1045.SecantMatrix.Root104
