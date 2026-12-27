module

public import Diameter.FourierReplay
import Diameter.BuildAfterSecantClose36

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem replay16 : replay 16 = true := by decide +kernel

end Erdos1045.Spectral.Prices
