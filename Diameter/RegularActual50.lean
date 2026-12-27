module

public import Diameter.Defs
public import Diameter.SecantFinal50
public import Diameter.SecantWon50
public import Diameter.SecantDispatchBase

/-!
# The selected stationary root at order 50

The comparison at the certified rational center is applied to the
isolated zero of the contact equations at that center.
-/

@[expose] public section

namespace Erdos1045.Secant

namespace Order50

open Stationary.Order50 (root)
open Stationary (points)

theorem selected_result : Word.Description (m := 25) (points root) :=
  result Stationary.Order50.reference rfl

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 50 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 50 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 50), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 50 : ℝ) < Real.log (M 50 / (50:ℝ)^50) ∧
    Real.log (M 50 / (50:ℝ)^50) < (GridTrial.target 50 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order50.reference rfl

theorem classified : Classified 25 :=
  ⟨Stationary.Order50.reference, selected_result⟩

theorem extend_through (h : Through 24) : Through 25 :=
  Through.next_order (k := 24) h classified

end Order50

end Erdos1045.Secant
