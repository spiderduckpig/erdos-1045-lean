module

public import Diameter.Defs
public import Diameter.SecantClose36
public import Diameter.RegularMedium
public import Diameter.StationaryValue36
import Diameter.BuildAfterSecantRange34

/-!
# Classification from the balanced orbit at order 36
-/

@[expose] public section

namespace Erdos1045.Secant.Order36

open Stationary.Order36 (root)
open Stationary (points)

theorem result : Word.Description (m := 18) (points root) :=
  Word.description_medium (by decide : 17 ≤ 18) (by decide) winner

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 36 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 36 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 36), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds :
    (GridTrial.target 36 : ℝ) < Real.log (M 36 / (36 : ℝ)^36) ∧
    Real.log (M 36 / (36 : ℝ)^36) < (GridTrial.target 36 : ℝ) + 1/10^20 := by
  rw [show M 36 = Δ (points root) from result.value]
  exact Stationary.Order36.value_bounds

end Erdos1045.Secant.Order36
