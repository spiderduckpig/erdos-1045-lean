module

public import Diameter.SecantBoxes18Part02

@[expose] public section

namespace Erdos1045.Secant.Order18

open Price

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch2 : List.all [74, 38, 170, 34, 8, 18] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order18
