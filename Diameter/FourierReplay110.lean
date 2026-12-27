module

public import Diameter.FourierReplay
import Diameter.BuildAfterStationaryGrid104MidPart01

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay110 : replay 110 = true := by decide +kernel
theorem replay112 : replay 112 = true := by decide +kernel
theorem replay114 : replay 114 = true := by decide +kernel
theorem replay116 : replay 116 = true := by decide +kernel

end Erdos1045.Spectral.Prices
