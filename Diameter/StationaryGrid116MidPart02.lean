module

public import Diameter.StationaryGrid116MidPart01
import Diameter.BuildAfterStationaryOrder114

@[expose] public section

namespace Erdos1045.Stationary.Order116

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock00 : Grid.Bulk.Rect precond jgrid 351 0 175 0 117 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 67)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order116
