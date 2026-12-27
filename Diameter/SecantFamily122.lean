module

public import Diameter.SecantFamily122Part01
import Diameter.BuildAfterStationaryGrid82Part01

@[expose] public section

namespace Erdos1045.Secant.Order122

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 1099510579200 = true := by decide +kernel

end Erdos1045.Secant.Order122
