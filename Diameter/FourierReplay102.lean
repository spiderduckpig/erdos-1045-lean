module

public import Diameter.FourierReplay
public import Diameter.FourierReplay102Chunk01
import Diameter.BuildGroup0326

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay106 : replay 106 = true := by decide +kernel
theorem replay108 : replay 108 = true := by decide +kernel

end Erdos1045.Spectral.Prices
