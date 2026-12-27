module

public import Diameter.StationaryGrid116MidPart03
import Diameter.BuildGroup0029

@[expose] public section

namespace Erdos1045.Stationary.Order116

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock02 : Grid.Bulk.Rect precond jgrid 351 0 175 234 351 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 67)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip0 : Grid.Bulk.Rect precond jgrid 351 0 175 0 351 :=
  (Grid.Bulk.Rect.cols inverseBlock00 (Grid.Bulk.Rect.cols inverseBlock01 inverseBlock02))

end Erdos1045.Stationary.Order116
