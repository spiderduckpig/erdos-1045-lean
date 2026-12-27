module

public import Diameter.StationaryGrid24Part01
import Diameter.BuildGroup0112

@[expose] public section

namespace Erdos1045.Stationary.Order24

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem defect_checked : Grid.checkDefect precond jgrid 75 = true :=
  Grid.Packed.defect (by decide)
    (Grid.Packed.triangle_bound precondRows (by decide : 53 ≤ 71))
    (Grid.Packed.triangle_bound jgridRows (by decide : 70 ≤ 90))
    (by decide +kernel)

end Erdos1045.Stationary.Order24
