module

public import Diameter.StationaryGrid94Part03
import Diameter.BuildGroup0108

@[expose] public section

namespace Erdos1045.Stationary.Order94

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock10 : Grid.Bulk.Rect precond jgrid 285 142 285 0 142 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 41) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order94
