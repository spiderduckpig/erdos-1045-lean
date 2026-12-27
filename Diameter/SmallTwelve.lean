module

public import Diameter.SmallConditional12
public import Diameter.ConvexLow

@[expose] public section

namespace Erdos1045

open Stationary Stationary.Order12

theorem matched_twelve {z : Fin 12 → ℂ} (hz : Optimal z) : Small.Matches z (points root) :=
  Small.matched12_of_perfect Optimal.perfect12 hz

theorem optimal_twelve : Optimal (points root) :=
  Small.optimal_of_matched canonical.1 matched_twelve

theorem M_twelve : M 12 = Δ (points root) := optimal_twelve.2.symm

theorem M_twelve_bounds :
    (target : ℝ) < Real.log (M 12 / (12:ℝ)^12) ∧
    Real.log (M 12 / (12:ℝ)^12) < (target : ℝ) + 1/10^20 := by
  rw [M_twelve]
  exact value_bounds

end Erdos1045
