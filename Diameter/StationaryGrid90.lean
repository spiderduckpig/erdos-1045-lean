module

public import Diameter.StationaryGrid90Part04

@[expose] public section

namespace Erdos1045.Stationary.Order90

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock11 : Grid.Bulk.Rect precond jgrid 273 136 273 136 273 :=
  Grid.Bulk.checked (s := 262144) (t := 256) (u := 40) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip1 : Grid.Bulk.Rect precond jgrid 273 136 273 0 273 :=
  (Grid.Bulk.Rect.cols inverseBlock10 inverseBlock11)

theorem defect_checked : Grid.checkDefect precond jgrid 273 = true :=
  Grid.Bulk.Rect.finish (Grid.Bulk.Rect.rows inverseStrip0 inverseStrip1)

end Erdos1045.Stationary.Order90
