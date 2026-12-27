module

public import Diameter.FourierReplay
public import Diameter.FourierReplay82Chunk01
import Diameter.BuildGroup0334

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay88 : replay 88 = true := by decide +kernel
theorem replay90 : replay 90 = true := by decide +kernel

end Erdos1045.Spectral.Prices
