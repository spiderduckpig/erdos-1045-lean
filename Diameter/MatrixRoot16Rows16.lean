module

public import Diameter.MatrixRoot16Input
import Diameter.MatrixRoot16Rows08

@[expose] public section

namespace Erdos1045.SecantMatrix.Root16

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 12000 in
theorem rows16 : checkRows 16 6 = true := by decide +kernel

end Erdos1045.SecantMatrix.Root16
