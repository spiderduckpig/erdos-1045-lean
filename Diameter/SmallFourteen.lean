module

public import Diameter.SmallConditional14
public import Diameter.ConvexLow

@[expose] public section

namespace Erdos1045

open Stationary Stationary.Order14

theorem matched_fourteen {z : Fin 14 → ℂ} (hz : Optimal z) : Small.Matches z (points root) :=
  Small.matched14_of_perfect Optimal.perfect14 hz

theorem optimal_fourteen : Optimal (points root) :=
  Small.optimal_of_matched canonical.1 matched_fourteen

theorem M_fourteen : M 14 = Δ (points root) := optimal_fourteen.2.symm

theorem M_fourteen_bounds :
    (target : ℝ) < Real.log (M 14 / (14:ℝ)^14) ∧
    Real.log (M 14 / (14:ℝ)^14) < (target : ℝ) + 1/10^20 := by
  rw [M_fourteen]
  exact value_bounds

end Erdos1045
