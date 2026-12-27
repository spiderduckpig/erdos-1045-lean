module

public import Diameter.FourierReplay
public import Diameter.FourierReplay110Chunk02
import Diameter.BuildGroup0355

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay116 : replay 116 = true := by decide +kernel

end Erdos1045.Spectral.Prices
