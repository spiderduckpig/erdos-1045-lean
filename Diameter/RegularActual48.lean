module

public import Diameter.Defs
public import Diameter.SecantFinal48
public import Diameter.SecantWon48
public import Diameter.SecantDispatchBase

/-!
# The selected stationary root at order 48

The comparison at the certified rational center is applied to the
isolated zero of the contact equations at that center.
-/

@[expose] public section

namespace Erdos1045.Secant

namespace Order48

open Stationary.Order48 (root)
open Stationary (points)

theorem selected_result : Word.Description (m := 24) (points root) :=
  result Stationary.Order48.reference rfl

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 48 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 48 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 48), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 48 : ℝ) < Real.log (M 48 / (48:ℝ)^48) ∧
    Real.log (M 48 / (48:ℝ)^48) < (GridTrial.target 48 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order48.reference rfl

theorem classified : Classified 24 :=
  ⟨Stationary.Order48.reference, selected_result⟩

theorem extend_through (h : Through 23) : Through 24 :=
  Through.next_order (k := 23) h classified

end Order48

end Erdos1045.Secant
