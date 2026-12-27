module

public import Diameter.StationarySamples36Part01
import Diameter.BuildAfterSmallCert10R13Data

@[expose] public section

namespace Erdos1045.Stationary.Order36

open Grid

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
theorem defect_checked : Grid.checkDefect precond jgrid 111 = true :=
  Grid.Packed.defect (by decide)
    (Grid.Packed.triangle_bound precondRows (by decide : 55 ≤ 71)) jgrid_bound
    (by decide +kernel)

end Erdos1045.Stationary.Order36
