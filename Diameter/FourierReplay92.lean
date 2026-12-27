module

public import Diameter.FourierReplay
public import Diameter.FourierReplay92Chunk01
import Diameter.BuildGroup0337

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay98 : replay 98 = true := by decide +kernel
theorem replay100 : replay 100 = true := by decide +kernel

end Erdos1045.Spectral.Prices
