module

public import Diameter.SecantBoxes18Part01
import Diameter.BuildAfterFiltersTablesG

@[expose] public section

namespace Erdos1045.Secant.Order18

open Price

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch1 : List.all [84, 20, 82, 36, 16, 42] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order18
