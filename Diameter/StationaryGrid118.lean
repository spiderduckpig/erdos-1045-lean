module

public import Diameter.StationaryGrid118Mid

@[expose] public section

namespace Erdos1045.Stationary.Order118

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock10 : Grid.Bulk.Rect precond jgrid 357 178 357 0 119 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 67)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock11 : Grid.Bulk.Rect precond jgrid 357 178 357 119 238 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 67)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock12 : Grid.Bulk.Rect precond jgrid 357 178 357 238 357 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 42) (v := 67)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip1 : Grid.Bulk.Rect precond jgrid 357 178 357 0 357 :=
  (Grid.Bulk.Rect.cols inverseBlock10 (Grid.Bulk.Rect.cols inverseBlock11 inverseBlock12))

theorem defect_checked : Grid.checkDefect precond jgrid 357 = true :=
  Grid.Bulk.Rect.finish (Grid.Bulk.Rect.rows inverseStrip0 inverseStrip1)

end Erdos1045.Stationary.Order118
