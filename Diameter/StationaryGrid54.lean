module

public import Diameter.StationaryGrid54Chunk01

@[expose] public section

namespace Erdos1045.Stationary.Order54

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock01 : Grid.Bulk.Rect precond jgrid 165 0 165 82 165 :=
  Grid.Bulk.checked (s := 524288) (t := 256) (u := 37) (v := 64)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip0 : Grid.Bulk.Rect precond jgrid 165 0 165 0 165 :=
  (Grid.Bulk.Rect.cols inverseBlock00 inverseBlock01)

theorem defect_checked : Grid.checkDefect precond jgrid 165 = true :=
  Grid.Bulk.Rect.finish inverseStrip0

end Erdos1045.Stationary.Order54
