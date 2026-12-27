module

public import Diameter.FourierReplay
public import Diameter.FourierReplay42Chunk01

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay52 : replay 52 = true := by decide +kernel
theorem replay54 : replay 54 = true := by decide +kernel
theorem replay56 : replay 56 = true := by decide +kernel

end Erdos1045.Spectral.Prices
