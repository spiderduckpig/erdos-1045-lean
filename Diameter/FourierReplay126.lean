module

public import Diameter.FourierReplay
import Diameter.BuildAfterAlgebraActive

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay126 : replay 126 = true := by decide +kernel

end Erdos1045.Spectral.Prices
