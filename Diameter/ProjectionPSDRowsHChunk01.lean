module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildGroup0212

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check116 : check 116 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
