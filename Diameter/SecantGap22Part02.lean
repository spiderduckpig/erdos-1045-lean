module

public import Diameter.SecantGap22Part01
import Diameter.BuildGroup0220

@[expose] public section

namespace Erdos1045.Secant.Order22

open SecantMatrix.Loser22 (gap)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch1 : List.all [92, 52, 24, 80, 40, 32] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order22
