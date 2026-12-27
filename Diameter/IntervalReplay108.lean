module

public import Diameter.Defs
public import Diameter.FourierReplay
public import Diameter.ProjectionPSDCheck
public import Diameter.IntervalFast

/-! # Localization checks for order 108 -/

@[expose] public section

namespace Erdos1045.Secant.Order108

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem rectangle_check : Spectral.Prices.replay 108 = true := by decide +kernel

theorem matrix_check : Cone.Plain.PSD.check 108 = true := by decide +kernel

theorem angle_check : GridAngle.Ticks.Verified 108 := by decide +kernel

end Erdos1045.Secant.Order108
