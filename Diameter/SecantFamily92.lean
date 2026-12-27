module

public import Diameter.SecantFamily92Part01
import Diameter.BuildAfterMatrixFrame92

@[expose] public section

namespace Erdos1045.Secant.Order92

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 1073709056 = true := by decide +kernel

end Erdos1045.Secant.Order92
