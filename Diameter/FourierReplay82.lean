module

public import Diameter.FourierReplay
import Diameter.BuildAfterFourierReplay70

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay82 : replay 82 = true := by decide +kernel
theorem replay84 : replay 84 = true := by decide +kernel
theorem replay86 : replay 86 = true := by decide +kernel
theorem replay88 : replay 88 = true := by decide +kernel
theorem replay90 : replay 90 = true := by decide +kernel

end Erdos1045.Spectral.Prices
