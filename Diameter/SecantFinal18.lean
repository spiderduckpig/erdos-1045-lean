module

public import Diameter.Defs
public import Diameter.SecantClose18
public import Diameter.WordGridBounds
public import Diameter.StationaryValue18

/-!
# The maximum and all optimizers at order 18
-/

@[expose] public section

namespace Erdos1045.Secant.Order18

open Stationary.Order18 (root)
open Stationary (points)

theorem result : Word.Description (m := 9) (points root) := by
  apply Word.description_of_gridLosers (by decide : 8 ≤ 9) (by decide) winner
  exact fun _ hc ↦ loser hc

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 18 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 18 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 18), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds : (GridTrial.target 18 : ℝ) < Real.log (M 18 / (18 : ℝ)^18) ∧
    Real.log (M 18 / (18 : ℝ)^18) < (GridTrial.target 18 : ℝ) + 1/10^20 := by
  rw [show M 18 = Δ (points root) from result.value]
  exact Stationary.Order18.value_bounds

end Erdos1045.Secant.Order18
