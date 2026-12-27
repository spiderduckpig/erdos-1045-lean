module

public import Diameter.SecantBoxes22Part01
import Diameter.BuildAfterFourierReplay82

@[expose] public section

namespace Erdos1045.Secant.Order22

open Price

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch1 : List.all [92, 52, 24, 80, 40, 32] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order22
