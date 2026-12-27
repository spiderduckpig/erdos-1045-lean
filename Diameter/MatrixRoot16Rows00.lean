module

public import Diameter.MatrixRoot16Input
import Diameter.MatrixLoser16B

@[expose] public section

namespace Erdos1045.SecantMatrix.Root16

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 12000 in
theorem rows0 : checkRows 0 8 = true := by decide +kernel

end Erdos1045.SecantMatrix.Root16
