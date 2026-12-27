module

public import Diameter.SecantFamily110Part01
import Diameter.BuildGroup0138

@[expose] public section

namespace Erdos1045.Secant.Order110

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 68719214592 = true := by decide +kernel

end Erdos1045.Secant.Order110
