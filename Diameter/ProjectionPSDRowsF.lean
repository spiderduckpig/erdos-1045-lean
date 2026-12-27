module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildAfterIntervalProofH

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check100 : check 100 = true := by decide +kernel
theorem check102 : check 102 = true := by decide +kernel
theorem check104 : check 104 = true := by decide +kernel
theorem check106 : check 106 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
