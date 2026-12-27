module

public import Diameter.StationaryGrid42Part01
import Diameter.BuildAfterSmallCert10R16Group2

@[expose] public section

namespace Erdos1045.Stationary.Order42

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem defect_checked : Grid.checkDefect precond jgrid 129 = true :=
  Grid.Packed.defect (by decide)
    (Grid.Packed.triangle_bound precondRows (by decide : 55 ≤ 71))
    (Grid.Packed.triangle_bound jgridRows (by decide : 72 ≤ 90))
    (by decide +kernel)

end Erdos1045.Stationary.Order42
