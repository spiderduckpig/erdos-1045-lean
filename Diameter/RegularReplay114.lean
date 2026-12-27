module

public import Diameter.FourierReplay
public import Diameter.ProjectionPSDCheck
public import Diameter.IntervalFast

/-! # Scalar, matrix and angle checks for order 114 -/

@[expose] public section

namespace Erdos1045.Secant.Order114

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem replay_checked : Spectral.Prices.replay 114 = true := by decide +kernel

theorem psd_checked : Cone.Plain.PSD.check 114 = true := by decide +kernel

theorem angles_checked : GridAngle.Ticks.Verified 114 := by decide +kernel

end Erdos1045.Secant.Order114
