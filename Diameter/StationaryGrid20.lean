module

public import Diameter.StationaryGrid20Part01

@[expose] public section

namespace Erdos1045.Stationary.Order20

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem defect_checked : Grid.checkDefect precond jgrid 63 = true := by decide +kernel

end Erdos1045.Stationary.Order20
