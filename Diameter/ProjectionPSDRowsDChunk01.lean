module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildGroup0211

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check78 : check 78 = true := by decide +kernel
theorem check80 : check 80 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
