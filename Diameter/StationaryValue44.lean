module

public import Diameter.StationaryValue
public import Diameter.StationaryOrder44
public import Diameter.IntervalWitness
import Diameter.BuildAfterStationaryValue74

@[expose] public section

namespace Erdos1045.Stationary.Order44

open Grid

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem root_tight : root ∈ Metric.closedBall (decode center) tightRadius :=
  certificate.tight nearby sharp_checked root_mem stationary

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem value_bounds :
    (GridTrial.target 44 : ℝ) < Real.log (Δ (points root) / (44:ℝ)^44) ∧
    Real.log (Δ (points root) / (44:ℝ)^44) < (GridTrial.target 44 : ℝ) + 1/10^20 := by
  have h : Value.Passes center (GridTrial.target 44) (GridTrial.target 44 + 1/10^20) 32 := by
    decide +kernel
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_ofNat] using h.log_bounds root_tight canonical.1

end Erdos1045.Stationary.Order44
