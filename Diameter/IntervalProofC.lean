module

public import Diameter.Defs
public import Diameter.IntervalFast
public import Diameter.IntervalProofCChunk01

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle58 : Verified 58 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle60 : Verified 60 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle62 : Verified 62 := by decide +kernel

end Erdos1045.GridAngle.Ticks
