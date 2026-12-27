module

public import Diameter.StationaryGrid124MidPart03
import Diameter.BuildGroup0017

@[expose] public section

namespace Erdos1045.Stationary.Order124

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock02 : Grid.Bulk.Rect precond jgrid 375 0 187 250 375 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 67)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip0 : Grid.Bulk.Rect precond jgrid 375 0 187 0 375 :=
  (Grid.Bulk.Rect.cols inverseBlock00 (Grid.Bulk.Rect.cols inverseBlock01 inverseBlock02))

end Erdos1045.Stationary.Order124
