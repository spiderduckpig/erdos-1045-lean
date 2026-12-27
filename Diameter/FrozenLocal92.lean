module

public import Diameter.Defs
public import Diameter.OddLocalGrid

/-! # The four localization checks at order 92 -/

@[expose] public section

namespace Erdos1045.Secant.Order92

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem replay_scalar : Spectral.Prices.replay 92 = true := by decide +kernel

theorem replay_matrix : Cone.Plain.PSD.check 92 = true := by decide +kernel

theorem replay_angles : GridAngle.Ticks.Verified 92 := by decide +kernel

theorem replay_nodes : GridAngle.Ticks.nodesOK (GridAngle.Ticks.circle 92) 92 := by decide +kernel

end Erdos1045.Secant.Order92
