module

public import Diameter.Defs
public import Diameter.IntervalFast
import Diameter.BuildAfterIntervalScoresI

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem middle126 : Verified 126 := by decide +kernel

end Erdos1045.GridAngle.Ticks
