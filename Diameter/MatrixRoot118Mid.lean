module

public import Diameter.MatrixRoot118Part0
public import Diameter.MatrixRoot118Part1
import Diameter.BuildAfterBoxSamplesHigh

@[expose] public section

namespace Erdos1045.SecantMatrix.Root118

theorem first : block 0 168 = true := by
  have h168 : block 0 168 = true :=
    Fixed.scan_join (a := 0) (b := 116) (c := 52) part0 part1
  exact h168

end Erdos1045.SecantMatrix.Root118
