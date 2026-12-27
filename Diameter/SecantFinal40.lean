module

public import Diameter.Defs
public import Diameter.SecantClose40
public import Diameter.RegularMedium
public import Diameter.StationaryValue40
import Diameter.BuildAfterSecantRange38

/-!
# Classification from the balanced orbit at order 40
-/

@[expose] public section

namespace Erdos1045.Secant.Order40

open Stationary.Order40 (root)
open Stationary (points)

theorem result : Word.Description (m := 20) (points root) :=
  Word.description_medium (by decide : 17 ≤ 20) (by decide) winner

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 40 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 40 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 40), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds :
    (GridTrial.target 40 : ℝ) < Real.log (M 40 / (40 : ℝ)^40) ∧
    Real.log (M 40 / (40 : ℝ)^40) < (GridTrial.target 40 : ℝ) + 1/10^20 := by
  rw [show M 40 = Δ (points root) from result.value]
  exact Stationary.Order40.value_bounds

end Erdos1045.Secant.Order40
