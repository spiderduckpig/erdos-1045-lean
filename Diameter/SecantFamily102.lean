module

public import Diameter.SecantFamily102Part01
import Diameter.BuildAfterStationarySamples58Part01

@[expose] public section

namespace Erdos1045.Secant.Order102

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 17179738112 = true := by decide +kernel

end Erdos1045.Secant.Order102
