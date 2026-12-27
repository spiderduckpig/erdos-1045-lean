module

public import Diameter.SecantFamily94Part01

@[expose] public section

namespace Erdos1045.Secant.Order94

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 2147418112 = true := by decide +kernel

end Erdos1045.Secant.Order94
