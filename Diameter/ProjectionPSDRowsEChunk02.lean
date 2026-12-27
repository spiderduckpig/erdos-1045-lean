module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsEChunk01
import Diameter.BuildGroup0225

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check94 : check 94 = true := by decide +kernel
theorem check96 : check 96 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
