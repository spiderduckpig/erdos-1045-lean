module

public import Diameter.SecantBoxes20Part04
import Diameter.BuildGroup0038

@[expose] public section

namespace Erdos1045.Secant.Order20

open Price

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch4 : List.all [42, 38, 34, 8, 18, 10] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order20
