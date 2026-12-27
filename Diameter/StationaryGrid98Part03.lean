module

public import Diameter.StationaryGrid98Part02

@[expose] public section

namespace Erdos1045.Stationary.Order98

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock01 : Grid.Bulk.Rect precond jgrid 297 0 148 148 297 :=
  Grid.Bulk.checked (s := 131072) (t := 256) (u := 41) (v := 66)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem inverseStrip0 : Grid.Bulk.Rect precond jgrid 297 0 148 0 297 :=
  (Grid.Bulk.Rect.cols inverseBlock00 inverseBlock01)

end Erdos1045.Stationary.Order98
