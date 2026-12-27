module

public import Diameter.FourierReplay
public import Diameter.FourierReplay58Chunk01

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay64 : replay 64 = true := by decide +kernel
theorem replay66 : replay 66 = true := by decide +kernel
theorem replay68 : replay 68 = true := by decide +kernel

end Erdos1045.Spectral.Prices
