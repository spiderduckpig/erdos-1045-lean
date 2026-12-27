module

public import Diameter.StationaryGrid90Part01
import Diameter.BuildAfterStationaryOrder88

@[expose] public section

namespace Erdos1045.Stationary.Order90

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock00 : Grid.Bulk.Rect precond jgrid 273 0 136 0 136 :=
  Grid.Bulk.checked (s := 262144) (t := 256) (u := 40) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order90
