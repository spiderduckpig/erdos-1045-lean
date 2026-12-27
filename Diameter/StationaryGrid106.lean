module

public import Diameter.StationaryGrid106Mid

@[expose] public section

namespace Erdos1045.Stationary.Order106

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock10 : Grid.Bulk.Rect precond jgrid 321 160 321 0 160 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock11 : Grid.Bulk.Rect precond jgrid 321 160 321 160 321 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip1 : Grid.Bulk.Rect precond jgrid 321 160 321 0 321 :=
  (Grid.Bulk.Rect.cols inverseBlock10 inverseBlock11)

theorem defect_checked : Grid.checkDefect precond jgrid 321 = true :=
  Grid.Bulk.Rect.finish (Grid.Bulk.Rect.rows inverseStrip0 inverseStrip1)

end Erdos1045.Stationary.Order106
