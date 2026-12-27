module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsEChunk02

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check98 : check 98 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
