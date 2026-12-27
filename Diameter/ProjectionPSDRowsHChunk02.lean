module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsHChunk01
import Diameter.BuildGroup0244

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check118 : check 118 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
