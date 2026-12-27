module

public import Diameter.StationaryValue
public import Diameter.StationaryOrder8
import Diameter.BuildAfterSecantClose44

@[expose] public section

namespace Erdos1045.Stationary.Order8

open Grid

def target : ℚ := 22352096026076852617 / 10^20

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem root_tight : root ∈ Metric.closedBall (decode center) tightRadius :=
  certificate.tight nearby (by decide +kernel) root_mem stationary

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem value_bounds :
    (target : ℝ) < Real.log (Δ (points root) / (8:ℝ)^8) ∧
    Real.log (Δ (points root) / (8:ℝ)^8) < (target : ℝ) + 1/10^20 := by
  have h : Value.Passes center (target) (target + 1/10^20) 32 := by
    decide +kernel
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_ofNat] using h.log_bounds root_tight canonical.1

end Erdos1045.Stationary.Order8
