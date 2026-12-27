module

public import Diameter.FourierReplay
import Diameter.BuildAfterMatrixRoot108Part1

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay118 : replay 118 = true := by decide +kernel
theorem replay120 : replay 120 = true := by decide +kernel
theorem replay122 : replay 122 = true := by decide +kernel
theorem replay124 : replay 124 = true := by decide +kernel

end Erdos1045.Spectral.Prices
