module

public import Diameter.StationaryGrid28Part01

@[expose] public section

namespace Erdos1045.Stationary.Order28

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem defect_checked : Grid.checkDefect precond jgrid 87 = true :=
  Grid.Packed.defect (by decide)
    (Grid.Packed.triangle_bound precondRows (by decide : 54 ≤ 71))
    (Grid.Packed.triangle_bound jgridRows (by decide : 71 ≤ 90))
    (by decide +kernel)

end Erdos1045.Stationary.Order28
