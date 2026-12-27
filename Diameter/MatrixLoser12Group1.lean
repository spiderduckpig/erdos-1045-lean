module

public import Diameter.MatrixLoser12Input
import Diameter.MatrixLoser12Group0
import Diameter.BuildAfterStationaryAngles32

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser12

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good10 : good 10 = true := by decide +kernel

theorem checked10 : test 10 0 25 = true := by
  have r0 : test 10 0 25 = true := by decide +kernel
  exact r0

end Erdos1045.SecantMatrix.Loser12
