module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsFChunk02

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check106 : check 106 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
