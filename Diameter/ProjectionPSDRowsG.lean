module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildAfterMatrixRoot74Part1

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check108 : check 108 = true := by decide +kernel
theorem check110 : check 110 = true := by decide +kernel
theorem check112 : check 112 = true := by decide +kernel
theorem check114 : check 114 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
