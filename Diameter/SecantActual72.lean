module

public import Diameter.Defs
public import Diameter.SecantReduction
public import Diameter.SecantWon72
public import Diameter.SecantFinal72

/-!
# The global maximum at order 72

The stationary reference is the unique optimizer up to the prescribed
motion and permutation.
-/

@[expose] public section

namespace Erdos1045.Secant.Order72

open Stationary.Order72 (root)
open Stationary (points)

theorem selected_result : Word.Description (m := 36) (points root) :=
  result Stationary.Order72.reference rfl

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 72 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 72 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 72), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 72 : ℝ) < Real.log (M 72 / (72:ℝ)^72) ∧
    Real.log (M 72 / (72:ℝ)^72) < (GridTrial.target 72 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order72.reference rfl

theorem selected_decimal :
    0.25452628334645129136 < Real.log (M 72 / (72:ℝ)^72) ∧
    Real.log (M 72 / (72:ℝ)^72) < 0.25452628334645129137 := by
  have h := selected_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

theorem classified : Classified 36 :=
  ⟨Stationary.Order72.reference, selected_result⟩

theorem extend_through (h : Through 35) : Through 36 :=
  Through.next_order h classified

end Erdos1045.Secant.Order72
