module

public import Diameter.Defs
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon56
public import Diameter.SecantFinal56

/-!
# The maximum and all optimizers at order 56

The stationary certificate fixes the root in the verified coordinate box.
The comparison applies at this root with the specified center.
-/

@[expose] public section

namespace Erdos1045.Secant.Order56

open Stationary (points)
open Stationary.Order56 (root)

theorem selected_result : Word.Description (m := 28) (points root) :=
  result Stationary.Order56.reference rfl

theorem selected_optimal : Optimal (points root) :=
  selected_result.optimal

theorem selected_value :
    M 56 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  exact_value Stationary.Order56.reference rfl

theorem selected_classification (z : Fin 56 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 56), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 56 : ℝ) < Real.log (M 56 / (56:ℝ)^56) ∧
    Real.log (M 56 / (56:ℝ)^56) < (GridTrial.target 56 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order56.reference rfl

theorem classified : Classified 28 :=
  ⟨Stationary.Order56.reference, selected_result⟩

theorem extend_through (h : Through 27) : Through 28 :=
  Through.next_order (k := 27) h classified

end Erdos1045.Secant.Order56
