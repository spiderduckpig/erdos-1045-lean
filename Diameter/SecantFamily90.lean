module

public import Diameter.SecantFamily90Part01
import Diameter.BuildAfterMatrixFrame90

@[expose] public section

namespace Erdos1045.Secant.Order90

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 1073709056 = true := by decide +kernel

end Erdos1045.Secant.Order90
