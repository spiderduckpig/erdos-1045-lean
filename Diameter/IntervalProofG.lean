module

public import Diameter.Defs
public import Diameter.IntervalFast
public import Diameter.IntervalProofGChunk02

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle102 : Verified 102 := by decide +kernel

end Erdos1045.GridAngle.Ticks
