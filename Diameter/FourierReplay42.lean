module

public import Diameter.FourierReplay
import Diameter.BuildAfterFourierReplay102

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay42 : replay 42 = true := by decide +kernel
theorem replay44 : replay 44 = true := by decide +kernel
theorem replay46 : replay 46 = true := by decide +kernel
theorem replay48 : replay 48 = true := by decide +kernel
theorem replay50 : replay 50 = true := by decide +kernel
theorem replay52 : replay 52 = true := by decide +kernel
theorem replay54 : replay 54 = true := by decide +kernel
theorem replay56 : replay 56 = true := by decide +kernel

end Erdos1045.Spectral.Prices
