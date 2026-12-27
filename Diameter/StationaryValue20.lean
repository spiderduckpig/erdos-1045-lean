module

public import Diameter.StationaryValue
public import Diameter.StationaryOrder20
public import Diameter.IntervalWitness
import Diameter.BuildAfterStationaryValue26

@[expose] public section

namespace Erdos1045.Stationary.Order20

open Grid

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem root_tight : root ∈ Metric.closedBall (decode center) tightRadius :=
  certificate.tight nearby (by decide +kernel) root_mem stationary

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem value_bounds :
    (GridTrial.target 20 : ℝ) < Real.log (Δ (points root) / (20:ℝ)^20) ∧
    Real.log (Δ (points root) / (20:ℝ)^20) < (GridTrial.target 20 : ℝ) + 1/10^20 := by
  have h : Value.Passes center (GridTrial.target 20) (GridTrial.target 20 + 1/10^20) 32 := by
    decide +kernel
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_ofNat] using h.log_bounds root_tight canonical.1

end Erdos1045.Stationary.Order20
