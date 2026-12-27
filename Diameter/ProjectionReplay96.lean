module

public import Diameter.Defs
public import Diameter.FourierReplay
public import Diameter.ProjectionPSDCheck
public import Diameter.IntervalFast

/-!
# Scalar, matrix and angle certificates at order 96

Each check uses the complete table for this order. The localization step
interprets these integer tests on the real coefficients and coordinates.
-/

@[expose] public section

namespace Erdos1045.Secant.Order96

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem rectangle_check : Spectral.Prices.replay 96 = true := by decide +kernel

theorem matrix_check : Cone.Plain.PSD.check 96 = true := by decide +kernel

theorem angle_check : GridAngle.Ticks.Verified 96 := by decide +kernel

end Erdos1045.Secant.Order96
