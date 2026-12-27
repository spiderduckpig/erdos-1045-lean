module

public import Diameter.StationaryGrid52Part01
public import Diameter.TailBulkSlice

@[expose] public section

namespace Erdos1045.Stationary.Order52

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock00 : Grid.Bulk.Rect precond jgrid 159 0 159 0 79 :=
  Grid.Bulk.checked (s := 524288) (t := 256) (u := 37) (v := 64)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order52
