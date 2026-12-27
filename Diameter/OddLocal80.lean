module

public import Diameter.OddLocalGrid

/-!
# Grid certificates at order 80
-/

@[expose] public section

namespace Erdos1045.Secant.Order80

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem replay_scalar : Spectral.Prices.replay 80 = true := by decide +kernel

theorem replay_matrix : Cone.Plain.PSD.check 80 = true := by decide +kernel

theorem replay_angles : GridAngle.Ticks.Verified 80 := by decide +kernel

theorem replay_nodes : GridAngle.Ticks.nodesOK (GridAngle.Ticks.circle 80) 80 := by decide +kernel

end Erdos1045.Secant.Order80
