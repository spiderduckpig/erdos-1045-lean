module

public import Diameter.SecantGap20Part04

@[expose] public section

namespace Erdos1045.Secant.Order20

open SecantMatrix.Loser20 (gap)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
theorem gapBatch4 : List.all [42, 38, 34, 8, 18, 10] checkGap = true := by decide +kernel

end Erdos1045.Secant.Order20
