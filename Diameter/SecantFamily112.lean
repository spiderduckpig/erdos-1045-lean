module

public import Diameter.SecantFamily112Part01
import Diameter.BuildAfterStationarySamples68Part01

@[expose] public section

namespace Erdos1045.Secant.Order112

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 137438429184 = true := by decide +kernel

end Erdos1045.Secant.Order112
