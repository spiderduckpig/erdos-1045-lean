module

public import Diameter.StationaryGrid66Part01
public import Diameter.TailBulkSlice

@[expose] public section

namespace Erdos1045.Stationary.Order66

set_option Elab.async false

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 12000 in
theorem inverseBlock00 : Grid.Bulk.Rect precond jgrid 201 0 201 0 100 :=
  Grid.Bulk.checked (s := 262144) (t := 256) (u := 39) (v := 65)
    (A := precondRows) (B := jgridRows) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1045.Stationary.Order66
