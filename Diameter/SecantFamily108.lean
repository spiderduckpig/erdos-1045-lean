module

public import Diameter.SecantFamily108Part01

@[expose] public section

namespace Erdos1045.Secant.Order108

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 68719214592 = true := by decide +kernel

end Erdos1045.Secant.Order108
