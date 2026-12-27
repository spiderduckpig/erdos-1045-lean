module

public import Diameter.Defs
public import Diameter.SecantClose44
public import Diameter.RegularMedium
public import Diameter.StationaryValue44
import Diameter.BuildAfterSecantRange42

/-!
# Classification from the balanced orbit at order 44
-/

@[expose] public section

namespace Erdos1045.Secant.Order44

open Stationary.Order44 (root)
open Stationary (points)

theorem result : Word.Description (m := 22) (points root) :=
  Word.description_medium (by decide : 17 ≤ 22) (by decide) winner

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 44 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 44 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 44), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds :
    (GridTrial.target 44 : ℝ) < Real.log (M 44 / (44 : ℝ)^44) ∧
    Real.log (M 44 / (44 : ℝ)^44) < (GridTrial.target 44 : ℝ) + 1/10^20 := by
  rw [show M 44 = Δ (points root) from result.value]
  exact Stationary.Order44.value_bounds

end Erdos1045.Secant.Order44
