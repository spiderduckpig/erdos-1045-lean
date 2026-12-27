module

public import Diameter.SecantFamily126Part01
import Diameter.BuildAfterStationaryGrid86Part01

@[expose] public section

namespace Erdos1045.Secant.Order126

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 4398044413952 = true := by decide +kernel

end Erdos1045.Secant.Order126
