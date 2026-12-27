module

public import Diameter.ProjectionPSDCheck
import Diameter.BuildAfterMatrixRoot90Part1

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check90 : check 90 = true := by decide +kernel
theorem check92 : check 92 = true := by decide +kernel
theorem check94 : check 94 = true := by decide +kernel
theorem check96 : check 96 = true := by decide +kernel
theorem check98 : check 98 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
