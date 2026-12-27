module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsBChunk01

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check58 : check 58 = true := by decide +kernel
theorem check60 : check 60 = true := by decide +kernel
theorem check62 : check 62 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
