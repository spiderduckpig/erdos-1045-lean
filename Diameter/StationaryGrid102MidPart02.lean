module

public import Diameter.StationaryGrid102MidPart01
import Diameter.BuildAfterStationaryOrder100

@[expose] public section

namespace Erdos1045.Stationary.Order102

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock00 : Grid.Bulk.Rect precond jgrid 309 0 154 0 154 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 41) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order102
