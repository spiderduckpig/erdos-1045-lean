module

public import Diameter.SecantFamily124Part01
import Diameter.BuildAfterStationaryGrid84Part01

@[expose] public section

namespace Erdos1045.Secant.Order124

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 2199021158400 = true := by decide +kernel

end Erdos1045.Secant.Order124
