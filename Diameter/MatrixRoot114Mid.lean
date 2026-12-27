module

public import Diameter.MatrixRoot114Part0
public import Diameter.MatrixRoot114Part1
import Diameter.BuildGroup0276

@[expose] public section

namespace Erdos1045.SecantMatrix.Root114

theorem first : block 0 163 = true := by
  have h163 : block 0 163 = true :=
    Fixed.scan_join (a := 0) (b := 116) (c := 47) part0 part1
  exact h163

end Erdos1045.SecantMatrix.Root114
