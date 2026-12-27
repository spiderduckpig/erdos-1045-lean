module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildGroup0207

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check48 : check 48 = true := by decide +kernel
theorem check50 : check 50 = true := by decide +kernel
theorem check52 : check 52 = true := by decide +kernel
theorem check54 : check 54 = true := by decide +kernel
theorem check56 : check 56 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
