module

public import Diameter.Defs
public import Diameter.SecantClose46
public import Diameter.RegularMedium
public import Diameter.StationaryValue46
import Diameter.BuildAfterStationarySelected120

/-!
# Classification from the balanced orbit at order 46
-/

@[expose] public section

namespace Erdos1045.Secant.Order46

open Stationary.Order46 (root)
open Stationary (points)

theorem result : Word.Description (m := 23) (points root) :=
  Word.description_medium (by decide : 17 ≤ 23) (by decide) winner

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 46 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 46 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 46), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds :
    (GridTrial.target 46 : ℝ) < Real.log (M 46 / (46 : ℝ)^46) ∧
    Real.log (M 46 / (46 : ℝ)^46) < (GridTrial.target 46 : ℝ) + 1/10^20 := by
  rw [show M 46 = Δ (points root) from result.value]
  exact Stationary.Order46.value_bounds

end Erdos1045.Secant.Order46
