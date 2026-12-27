module

public import Diameter.FourierReplay
import Diameter.BuildAfterConeSubsetBest

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay92 : replay 92 = true := by decide +kernel
theorem replay94 : replay 94 = true := by decide +kernel
theorem replay96 : replay 96 = true := by decide +kernel
theorem replay98 : replay 98 = true := by decide +kernel
theorem replay100 : replay 100 = true := by decide +kernel

end Erdos1045.Spectral.Prices
