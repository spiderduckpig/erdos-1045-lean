module

public import Diameter.SecantBoxes20Part01
import Diameter.BuildAfterStationarySamples94

@[expose] public section

namespace Erdos1045.Secant.Order20

open Price

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem boxBatch1 : List.all [204, 44, 40, 76, 178, 172] checkVertices = true := by decide +kernel

end Erdos1045.Secant.Order20
