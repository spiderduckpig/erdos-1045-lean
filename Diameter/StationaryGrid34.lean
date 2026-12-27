module

public import Diameter.StationaryGrid34Part01
import Diameter.BuildAfterSmallCert10R10Group2

@[expose] public section

namespace Erdos1045.Stationary.Order34

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem defect_checked : Grid.checkDefect precond jgrid 105 = true :=
  Grid.Packed.defect (by decide)
    (Grid.Packed.triangle_bound precondRows (by decide : 55 ≤ 71))
    (Grid.Packed.triangle_bound jgridRows (by decide : 71 ≤ 90))
    (by decide +kernel)

end Erdos1045.Stationary.Order34
