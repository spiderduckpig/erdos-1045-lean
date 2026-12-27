module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsDChunk02
import Diameter.BuildGroup0326

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check86 : check 86 = true := by decide +kernel
theorem check88 : check 88 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
