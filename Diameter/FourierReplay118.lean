module

public import Diameter.FourierReplay
public import Diameter.FourierReplay118Chunk02

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem replay124 : replay 124 = true := by decide +kernel

end Erdos1045.Spectral.Prices
