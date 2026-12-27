module

public import Diameter.StationaryGrid82Part02
import Diameter.BuildGroup0114

@[expose] public section

namespace Erdos1045.Stationary.Order82

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock01 : Grid.Bulk.Rect precond jgrid 249 0 249 124 249 :=
  Grid.Bulk.checked (s := 262144) (t := 256) (u := 40) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip0 : Grid.Bulk.Rect precond jgrid 249 0 249 0 249 :=
  (Grid.Bulk.Rect.cols inverseBlock00 inverseBlock01)

theorem defect_checked : Grid.checkDefect precond jgrid 249 = true :=
  Grid.Bulk.Rect.finish inverseStrip0

end Erdos1045.Stationary.Order82
