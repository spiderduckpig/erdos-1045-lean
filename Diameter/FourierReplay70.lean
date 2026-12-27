module

public import Diameter.FourierReplay
import Diameter.BuildAfterStationaryGrid106MidPart01

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay70 : replay 70 = true := by decide +kernel
theorem replay72 : replay 72 = true := by decide +kernel
theorem replay74 : replay 74 = true := by decide +kernel
theorem replay76 : replay 76 = true := by decide +kernel
theorem replay78 : replay 78 = true := by decide +kernel
theorem replay80 : replay 80 = true := by decide +kernel

end Erdos1045.Spectral.Prices
