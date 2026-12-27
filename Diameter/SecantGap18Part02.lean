module

public import Diameter.SecantGap18Part01

@[expose] public section

namespace Erdos1045.Secant.Order18

open SecantMatrix.Loser18 (gap)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch1 : List.all [84, 20, 82, 36, 16, 42] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order18
