module

public import Diameter.StationaryGrid76Chunk01
import Diameter.BuildGroup0150

@[expose] public section

namespace Erdos1045.Stationary.Order76

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock01 : Grid.Bulk.Rect precond jgrid 231 0 231 115 231 :=
  Grid.Bulk.checked (s := 262144) (t := 256) (u := 39) (v := 65)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip0 : Grid.Bulk.Rect precond jgrid 231 0 231 0 231 :=
  (Grid.Bulk.Rect.cols inverseBlock00 inverseBlock01)

theorem defect_checked : Grid.checkDefect precond jgrid 231 = true :=
  Grid.Bulk.Rect.finish inverseStrip0

end Erdos1045.Stationary.Order76
