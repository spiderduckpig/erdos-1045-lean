module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildAfterFourierReplay110

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check64 : check 64 = true := by decide +kernel
theorem check66 : check 66 = true := by decide +kernel
theorem check68 : check 68 = true := by decide +kernel
theorem check70 : check 70 = true := by decide +kernel
theorem check72 : check 72 = true := by decide +kernel
theorem check74 : check 74 = true := by decide +kernel
theorem check76 : check 76 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
