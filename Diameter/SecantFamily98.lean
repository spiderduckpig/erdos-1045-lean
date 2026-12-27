module

public import Diameter.SecantFamily98Part01

@[expose] public section

namespace Erdos1045.Secant.Order98

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 4294901760 = true := by decide +kernel

end Erdos1045.Secant.Order98
