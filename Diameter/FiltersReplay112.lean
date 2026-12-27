module

public import Diameter.FourierReplay
public import Diameter.ProjectionPSDCheck
public import Diameter.IntervalFast

/-!
# Localization inputs at order 112

The three tests cover all certified prices, positive semidefinite
matrices and intermediate chord angles required at this order.
-/

@[expose] public section

namespace Erdos1045.Secant.Order112

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem rectangle_check : Spectral.Prices.replay 112 = true := by decide +kernel

theorem matrix_check : Cone.Plain.PSD.check 112 = true := by decide +kernel

theorem angle_check : GridAngle.Ticks.Verified 112 := by decide +kernel

end Erdos1045.Secant.Order112
