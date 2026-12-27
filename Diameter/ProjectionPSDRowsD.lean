module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildAfterMatrixRoot82Part1

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check78 : check 78 = true := by decide +kernel
theorem check80 : check 80 = true := by decide +kernel
theorem check82 : check 82 = true := by decide +kernel
theorem check84 : check 84 = true := by decide +kernel
theorem check86 : check 86 = true := by decide +kernel
theorem check88 : check 88 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
