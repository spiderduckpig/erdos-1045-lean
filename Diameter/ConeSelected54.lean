module

public import Diameter.Defs
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon54
public import Diameter.SecantFinal54

/-!
# The maximum and all optimizers at order 54

The stationary certificate fixes the root in the verified coordinate box.
The comparison applies at this root with the specified center.
-/

@[expose] public section

namespace Erdos1045.Secant.Order54

open Stationary (points)
open Stationary.Order54 (root)

theorem selected_result : Word.Description (m := 27) (points root) :=
  result Stationary.Order54.reference rfl

theorem selected_optimal : Optimal (points root) :=
  selected_result.optimal

theorem selected_value :
    M 54 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  exact_value Stationary.Order54.reference rfl

theorem selected_classification (z : Fin 54 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 54), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 54 : ℝ) < Real.log (M 54 / (54:ℝ)^54) ∧
    Real.log (M 54 / (54:ℝ)^54) < (GridTrial.target 54 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order54.reference rfl

theorem classified : Classified 27 :=
  ⟨Stationary.Order54.reference, selected_result⟩

theorem extend_through (h : Through 26) : Through 27 :=
  Through.next_order (k := 26) h classified

end Erdos1045.Secant.Order54
