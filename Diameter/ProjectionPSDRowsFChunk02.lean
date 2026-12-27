module

public import Diameter.ProjectionPSDCheck
public import Diameter.ProjectionPSDRowsFChunk01
import Diameter.BuildGroup0268

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check104 : check 104 = true := by decide +kernel

end Erdos1045.Cone.Plain.PSD
