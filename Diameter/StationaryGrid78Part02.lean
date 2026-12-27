module

public import Diameter.StationaryGrid78Part01
import Diameter.BuildAfterStationaryOrder76

@[expose] public section

namespace Erdos1045.Stationary.Order78

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock00 : Grid.Bulk.Rect precond jgrid 237 0 237 0 118 :=
  Grid.Bulk.checked (s := 262144) (t := 256) (u := 40) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order78
