module

public import Diameter.FourierReplay
import Diameter.BuildGroup0236

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay102 : replay 102 = true := by decide +kernel
theorem replay104 : replay 104 = true := by decide +kernel

end Erdos1045.Spectral.Prices
