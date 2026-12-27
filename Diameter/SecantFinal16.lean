module

public import Diameter.Defs
public import Diameter.SecantSixteen
public import Diameter.WordLocalized16
public import Diameter.StationaryValue16

/-!
# The maximum and all optimizers at order sixteen

The root is specified in a closed ball by the stationary equations in a
fixed gauge. The global conclusion is independent of the labeling and of
the rigid motion used to normalize an optimizer.
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

open Stationary.Order16 (root)
open Stationary (points)

theorem result : Word.Description (m := 8) (points root) :=
  description Cone.Plain.localizes16

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 16 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 16 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 16), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds : (GridTrial.target 16 : ℝ) < Real.log (M 16 / (16 : ℝ)^16) ∧
    Real.log (M 16 / (16 : ℝ)^16) < (GridTrial.target 16 : ℝ) + 1/10^20 := by
  rw [show M 16 = Δ (points root) from result.value]
  exact Stationary.Order16.value_bounds

end Erdos1045.Secant.Order16
