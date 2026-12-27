module

public import Diameter.Defs
public import Diameter.SecantClose38
public import Diameter.RegularMedium
public import Diameter.StationaryValue38
import Diameter.BuildAfterSecantRange36

/-!
# Classification from the balanced orbit at order 38
-/

@[expose] public section

namespace Erdos1045.Secant.Order38

open Stationary.Order38 (root)
open Stationary (points)

theorem result : Word.Description (m := 19) (points root) :=
  Word.description_medium (by decide : 17 ≤ 19) (by decide) winner

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 38 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 38 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 38), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds :
    (GridTrial.target 38 : ℝ) < Real.log (M 38 / (38 : ℝ)^38) ∧
    Real.log (M 38 / (38 : ℝ)^38) < (GridTrial.target 38 : ℝ) + 1/10^20 := by
  rw [show M 38 = Δ (points root) from result.value]
  exact Stationary.Order38.value_bounds

end Erdos1045.Secant.Order38
