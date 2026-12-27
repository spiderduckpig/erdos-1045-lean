module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsDChunk01
import Diameter.BuildGroup0244

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check82 : check 82 = true := by decide +kernel
theorem check84 : check 84 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
