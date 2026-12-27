module

public import Diameter.StationaryGrid68Chunk01
import Diameter.BuildGroup0189

@[expose] public section

namespace Erdos1045.Stationary.Order68

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock01 : Grid.Bulk.Rect precond jgrid 207 0 207 103 207 :=
  Grid.Bulk.checked (s := 262144) (t := 256) (u := 39) (v := 65)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip0 : Grid.Bulk.Rect precond jgrid 207 0 207 0 207 :=
  (Grid.Bulk.Rect.cols inverseBlock00 inverseBlock01)

theorem defect_checked : Grid.checkDefect precond jgrid 207 = true :=
  Grid.Bulk.Rect.finish inverseStrip0

end Erdos1045.Stationary.Order68
