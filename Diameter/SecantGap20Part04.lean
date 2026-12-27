module

public import Diameter.SecantGap20Part03

@[expose] public section

namespace Erdos1045.Secant.Order20

open SecantMatrix.Loser20 (gap)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch3 : List.all [20, 68, 170, 146, 16, 74] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order20
