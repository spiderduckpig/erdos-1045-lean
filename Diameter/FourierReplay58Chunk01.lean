module

public import Diameter.FourierReplay
import Diameter.BuildGroup0235

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay58 : replay 58 = true := by decide +kernel
theorem replay60 : replay 60 = true := by decide +kernel
theorem replay62 : replay 62 = true := by decide +kernel

end Erdos1045.Spectral.Prices
