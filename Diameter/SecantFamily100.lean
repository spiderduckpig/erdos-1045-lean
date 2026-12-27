module

public import Diameter.SecantFamily100Part01
import Diameter.BuildAfterMatrixRoot62Part1

@[expose] public section

namespace Erdos1045.Secant.Order100

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 8589803520 = true := by decide +kernel

end Erdos1045.Secant.Order100
