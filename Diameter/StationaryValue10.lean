module

public import Diameter.StationaryValue
public import Diameter.StationaryOrder10
import Diameter.BuildAfterSmallCert10R9

@[expose] public section

namespace Erdos1045.Stationary.Order10

open Grid

def target : ℚ := 22474582660431496137 / 10^20

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem root_tight : root ∈ Metric.closedBall (decode center) tightRadius :=
  certificate.tight nearby (by decide +kernel) root_mem stationary

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem value_bounds :
    (target : ℝ) < Real.log (Δ (points root) / (10:ℝ)^10) ∧
    Real.log (Δ (points root) / (10:ℝ)^10) < (target : ℝ) + 1/10^20 := by
  have h : Value.Passes center (target) (target + 1/10^20) 32 := by
    decide +kernel
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_ofNat] using h.log_bounds root_tight canonical.1

end Erdos1045.Stationary.Order10
