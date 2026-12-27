module

public import Diameter.MatrixRoot16Input
import Diameter.MatrixRoot16Rows16

@[expose] public section

namespace Erdos1045.SecantMatrix.Root16

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 12000 in
theorem rows22 : checkRows 22 5 = true := by decide +kernel

end Erdos1045.SecantMatrix.Root16
