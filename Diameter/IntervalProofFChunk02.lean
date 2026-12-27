module

public import Diameter.Defs
public import Diameter.IntervalFast
public import Diameter.IntervalProofFChunk01

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle90 : Verified 90 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle92 : Verified 92 := by decide +kernel


end Erdos1045.GridAngle.Ticks
