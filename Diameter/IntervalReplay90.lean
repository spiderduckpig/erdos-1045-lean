module

public import Diameter.Defs
public import Diameter.FourierReplay
public import Diameter.ProjectionPSDCheck
public import Diameter.IntervalFast

/-! # Localization checks for order 90 -/

@[expose] public section

namespace Erdos1045.Secant.Order90

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem rectangle_check : Spectral.Prices.replay 90 = true := by decide +kernel

theorem matrix_check : Cone.Plain.PSD.check 90 = true := by decide +kernel

theorem angle_check : GridAngle.Ticks.Verified 90 := by decide +kernel

end Erdos1045.Secant.Order90
