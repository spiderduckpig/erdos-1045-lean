module

public import Diameter.StationaryValue
public import Diameter.StationaryOrder28
public import Diameter.IntervalWitness
import Diameter.BuildAfterStationaryValue22

@[expose] public section

namespace Erdos1045.Stationary.Order28

open Grid

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem root_tight : root ∈ Metric.closedBall (decode center) tightRadius :=
  certificate.tight nearby (by decide +kernel) root_mem stationary

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem value_bounds :
    (GridTrial.target 28 : ℝ) < Real.log (Δ (points root) / (28:ℝ)^28) ∧
    Real.log (Δ (points root) / (28:ℝ)^28) < (GridTrial.target 28 : ℝ) + 1/10^20 := by
  have h : Value.Passes center (GridTrial.target 28) (GridTrial.target 28 + 1/10^20) 32 := by
    decide +kernel
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_ofNat] using h.log_bounds root_tight canonical.1

end Erdos1045.Stationary.Order28
