module

public import Diameter.StationaryGrid84Part02

@[expose] public section

namespace Erdos1045.Stationary.Order84

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock01 : Grid.Bulk.Rect precond jgrid 255 0 255 127 255 :=
  Grid.Bulk.checked (s := 262144) (t := 256) (u := 40) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip0 : Grid.Bulk.Rect precond jgrid 255 0 255 0 255 :=
  (Grid.Bulk.Rect.cols inverseBlock00 inverseBlock01)

theorem defect_checked : Grid.checkDefect precond jgrid 255 = true :=
  Grid.Bulk.Rect.finish inverseStrip0

end Erdos1045.Stationary.Order84
