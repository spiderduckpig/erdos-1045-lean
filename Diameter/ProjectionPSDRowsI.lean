module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildAfterMatrixRoot80Part1

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check122 : check 122 = true := by decide +kernel
theorem check124 : check 124 = true := by decide +kernel
theorem check126 : check 126 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
