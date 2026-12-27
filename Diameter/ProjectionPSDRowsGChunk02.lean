module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsGChunk01
import Diameter.BuildGroup0211

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check112 : check 112 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
