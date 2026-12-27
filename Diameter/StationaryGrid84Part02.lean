module

public import Diameter.StationaryGrid84Part01
import Diameter.BuildAfterStationaryOrder82

@[expose] public section

namespace Erdos1045.Stationary.Order84

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock00 : Grid.Bulk.Rect precond jgrid 255 0 255 0 127 :=
  Grid.Bulk.checked (s := 262144) (t := 256) (u := 40) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order84
