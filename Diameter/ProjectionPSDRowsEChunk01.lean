module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildGroup0196

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check90 : check 90 = true := by decide +kernel
theorem check92 : check 92 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
