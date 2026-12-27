module

public import Diameter.StationaryGrid124MidPart01
import Diameter.BuildAfterStationaryAngles122Part01

@[expose] public section

namespace Erdos1045.Stationary.Order124

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock00 : Grid.Bulk.Rect precond jgrid 375 0 187 0 125 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 67)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order124
