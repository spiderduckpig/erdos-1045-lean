module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsCChunk01
import Diameter.BuildGroup0246

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check72 : check 72 = true := by decide +kernel
theorem check74 : check 74 = true := by decide +kernel
theorem check76 : check 76 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
