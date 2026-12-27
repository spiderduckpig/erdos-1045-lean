module

public import Diameter.SecantBoxes20Part02
import Diameter.BuildGroup0025

@[expose] public section

namespace Erdos1045.Secant.Order20

open Price

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch2 : List.all [84, 72, 148, 82, 12, 36] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order20
