module

public import Diameter.Defs
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon52
public import Diameter.SecantFinal52

/-!
# The maximum and all optimizers at order 52

The stationary certificate fixes the root in the verified coordinate box.
The comparison applies at this root with the specified center.
-/

@[expose] public section

namespace Erdos1045.Secant.Order52

open Stationary (points)
open Stationary.Order52 (root)

theorem selected_result : Word.Description (m := 26) (points root) :=
  result Stationary.Order52.reference rfl

theorem selected_optimal : Optimal (points root) :=
  selected_result.optimal

theorem selected_value :
    M 52 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  exact_value Stationary.Order52.reference rfl

theorem selected_classification (z : Fin 52 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 52), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 52 : ℝ) < Real.log (M 52 / (52:ℝ)^52) ∧
    Real.log (M 52 / (52:ℝ)^52) < (GridTrial.target 52 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order52.reference rfl

theorem classified : Classified 26 :=
  ⟨Stationary.Order52.reference, selected_result⟩

theorem extend_through (h : Through 25) : Through 26 :=
  Through.next_order (k := 25) h classified

end Erdos1045.Secant.Order52
