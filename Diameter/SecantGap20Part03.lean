module

public import Diameter.SecantGap20Part02
import Diameter.BuildGroup0141

@[expose] public section

namespace Erdos1045.Secant.Order20

open SecantMatrix.Loser20 (gap)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch2 : List.all [84, 72, 148, 82, 12, 36] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order20
