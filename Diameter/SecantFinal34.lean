module

public import Diameter.Defs
public import Diameter.SecantClose34
public import Diameter.RegularMedium
public import Diameter.StationaryValue34
import Diameter.BuildGroup0389

/-!
# Classification from the balanced orbit at order 34
-/

@[expose] public section

namespace Erdos1045.Secant.Order34

open Stationary.Order34 (root)
open Stationary (points)

theorem result : Word.Description (m := 17) (points root) :=
  Word.description_medium (by decide : 17 ≤ 17) (by decide) winner

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 34 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 34 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 34), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds :
    (GridTrial.target 34 : ℝ) < Real.log (M 34 / (34 : ℝ)^34) ∧
    Real.log (M 34 / (34 : ℝ)^34) < (GridTrial.target 34 : ℝ) + 1/10^20 := by
  rw [show M 34 = Δ (points root) from result.value]
  exact Stationary.Order34.value_bounds

end Erdos1045.Secant.Order34
