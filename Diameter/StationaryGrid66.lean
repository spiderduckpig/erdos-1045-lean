module

public import Diameter.StationaryGrid66Part01
import Diameter.BuildAfterMatrixRoot70Part1

@[expose] public section

namespace Erdos1045.Stationary.Order66

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem defect_checked : Grid.checkDefect precond jgrid 201 = true :=
  Grid.Bulk.scaled_defect (s := 262144) (t := 256) (u := 39) (v := 65)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order66
