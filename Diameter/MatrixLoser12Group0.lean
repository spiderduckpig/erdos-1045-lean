module

public import Diameter.MatrixLoser12Input
import Diameter.BuildAfterStationarySamples78

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser12

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good0 : good 0 = true := by decide +kernel

theorem checked0 : test 0 0 25 = true := by
  have r0 : test 0 0 25 = true := by decide +kernel
  exact r0

theorem good2 : good 2 = true := by decide +kernel

theorem checked2 : test 2 0 25 = true := by
  have r0 : test 2 0 25 = true := by decide +kernel
  exact r0

theorem good4 : good 4 = true := by decide +kernel

theorem checked4 : test 4 0 25 = true := by
  have r0 : test 4 0 25 = true := by decide +kernel
  exact r0

end Erdos1045.SecantMatrix.Loser12
