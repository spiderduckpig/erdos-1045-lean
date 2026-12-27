module

public import Diameter.MatrixRoot102Part0
public import Diameter.MatrixRoot102Part1
import Diameter.BuildGroup0347

@[expose] public section

namespace Erdos1045.SecantMatrix.Root102

theorem first : block 0 148 = true := by
  have h148 : block 0 148 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 47) part0 part1
  exact h148

end Erdos1045.SecantMatrix.Root102
