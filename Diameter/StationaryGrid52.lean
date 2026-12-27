module

public import Diameter.StationaryGrid52Chunk01
import Diameter.BuildGroup0267

@[expose] public section

namespace Erdos1045.Stationary.Order52

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock01 : Grid.Bulk.Rect precond jgrid 159 0 159 79 159 :=
  Grid.Bulk.checked (s := 524288) (t := 256) (u := 37) (v := 64)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip0 : Grid.Bulk.Rect precond jgrid 159 0 159 0 159 :=
  (Grid.Bulk.Rect.cols inverseBlock00 inverseBlock01)

theorem defect_checked : Grid.checkDefect precond jgrid 159 = true :=
  Grid.Bulk.Rect.finish inverseStrip0

end Erdos1045.Stationary.Order52
