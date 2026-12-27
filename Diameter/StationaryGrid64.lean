module

public import Diameter.StationaryGrid64Part01
import Diameter.BuildAfterSmallCert10R29

@[expose] public section

namespace Erdos1045.Stationary.Order64

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem defect_checked : Grid.checkDefect precond jgrid 195 = true :=
  Grid.Bulk.scaled_defect (s := 524288) (t := 256) (u := 38) (v := 65)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order64
