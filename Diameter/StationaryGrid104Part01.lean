module

public import Diameter.StationaryGrid104Mid
import Diameter.BuildGroup0049

@[expose] public section

namespace Erdos1045.Stationary.Order104

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock10 : Grid.Bulk.Rect precond jgrid 315 157 315 0 157 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order104
