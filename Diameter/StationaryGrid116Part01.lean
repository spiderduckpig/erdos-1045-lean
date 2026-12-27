module

public import Diameter.StationaryGrid116Mid

@[expose] public section

namespace Erdos1045.Stationary.Order116

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock10 : Grid.Bulk.Rect precond jgrid 351 175 351 0 117 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 67)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order116
