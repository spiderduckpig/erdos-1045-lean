module

public import Diameter.Defs
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon58
public import Diameter.SecantFinal58

/-!
# The maximum and all optimizers at order 58

The stationary certificate fixes the root in the verified coordinate box.
The comparison applies at this root with the specified center.
-/

@[expose] public section

namespace Erdos1045.Secant.Order58

open Stationary (points)
open Stationary.Order58 (root)

theorem selected_result : Word.Description (m := 29) (points root) :=
  result Stationary.Order58.reference rfl

theorem selected_optimal : Optimal (points root) :=
  selected_result.optimal

theorem selected_value :
    M 58 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  exact_value Stationary.Order58.reference rfl

theorem selected_classification (z : Fin 58 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 58), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 58 : ℝ) < Real.log (M 58 / (58:ℝ)^58) ∧
    Real.log (M 58 / (58:ℝ)^58) < (GridTrial.target 58 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order58.reference rfl

theorem classified : Classified 29 :=
  ⟨Stationary.Order58.reference, selected_result⟩

theorem extend_through (h : Through 28) : Through 29 :=
  Through.next_order (k := 28) h classified

end Erdos1045.Secant.Order58
