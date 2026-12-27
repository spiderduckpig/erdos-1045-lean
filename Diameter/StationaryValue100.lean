module

public import Diameter.StationaryValue
public import Diameter.StationaryOrder100
public import Diameter.IntervalWitness
import Diameter.BuildAfterStationaryAngles100

@[expose] public section

namespace Erdos1045.Stationary.Order100

open Grid

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem root_tight : root ∈ Metric.closedBall (decode center) tightRadius :=
  certificate.tight nearby root_mem stationary

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem value_bounds :
    (GridTrial.target 100 : ℝ) < Real.log (Δ (points root) / (100:ℝ)^100) ∧
    Real.log (Δ (points root) / (100:ℝ)^100) < (GridTrial.target 100 : ℝ) + 1/10^20 := by
  have h : Value.Passes center (GridTrial.target 100) (GridTrial.target 100 + 1/10^20) 32 := by
    decide +kernel
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_ofNat] using h.log_bounds root_tight canonical.1

end Erdos1045.Stationary.Order100
