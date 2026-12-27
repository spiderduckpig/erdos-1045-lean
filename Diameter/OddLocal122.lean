module

public import Diameter.OddLocalGrid

/-!
# Grid certificates at order 122
-/

@[expose] public section

namespace Erdos1045.Secant.Order122

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem replay_scalar : Spectral.Prices.replay 122 = true := by decide +kernel

theorem replay_matrix : Cone.Plain.PSD.check 122 = true := by decide +kernel

theorem replay_angles : GridAngle.Ticks.Verified 122 := by decide +kernel

theorem replay_nodes : GridAngle.Ticks.nodesOK (GridAngle.Ticks.circle 122) 122 := by decide +kernel

end Erdos1045.Secant.Order122
