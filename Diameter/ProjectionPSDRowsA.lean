module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildAfterIntervalProofB

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check16 : check 16 = true := by decide +kernel
theorem check18 : check 18 = true := by decide +kernel
theorem check20 : check 20 = true := by decide +kernel
theorem check22 : check 22 = true := by decide +kernel
theorem check24 : check 24 = true := by decide +kernel
theorem check26 : check 26 = true := by decide +kernel
theorem check28 : check 28 = true := by decide +kernel
theorem check30 : check 30 = true := by decide +kernel
theorem check32 : check 32 = true := by decide +kernel
theorem check34 : check 34 = true := by decide +kernel
theorem check36 : check 36 = true := by decide +kernel
theorem check38 : check 38 = true := by decide +kernel
theorem check40 : check 40 = true := by decide +kernel
theorem check42 : check 42 = true := by decide +kernel
theorem check44 : check 44 = true := by decide +kernel
theorem check46 : check 46 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
