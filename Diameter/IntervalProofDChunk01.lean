module

public import Diameter.Defs
public import Diameter.IntervalFast
import Diameter.BuildGroup0221

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle64 : Verified 64 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle66 : Verified 66 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle68 : Verified 68 := by decide +kernel


end Erdos1045.GridAngle.Ticks
