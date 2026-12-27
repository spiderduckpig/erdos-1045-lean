module

public import Diameter.SecantBoxes20Part03
import Diameter.BuildGroup0031

@[expose] public section

namespace Erdos1045.Secant.Order20

open Price

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch3 : List.all [20, 68, 170, 146, 16, 74] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order20
