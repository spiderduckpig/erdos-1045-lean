module

public import Diameter.FourierReplay
public import Diameter.FourierReplay110Chunk01
import Diameter.BuildGroup0274

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay114 : replay 114 = true := by decide +kernel

end Erdos1045.Spectral.Prices
