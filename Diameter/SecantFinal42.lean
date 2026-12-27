module

public import Diameter.Defs
public import Diameter.SecantClose42
public import Diameter.RegularMedium
public import Diameter.StationaryValue42
import Diameter.BuildAfterSecantRange40

/-!
# Classification from the balanced orbit at order 42
-/

@[expose] public section

namespace Erdos1045.Secant.Order42

open Stationary.Order42 (root)
open Stationary (points)

theorem result : Word.Description (m := 21) (points root) :=
  Word.description_medium (by decide : 17 ≤ 21) (by decide) winner

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 42 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 42 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 42), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds :
    (GridTrial.target 42 : ℝ) < Real.log (M 42 / (42 : ℝ)^42) ∧
    Real.log (M 42 / (42 : ℝ)^42) < (GridTrial.target 42 : ℝ) + 1/10^20 := by
  rw [show M 42 = Δ (points root) from result.value]
  exact Stationary.Order42.value_bounds

end Erdos1045.Secant.Order42
