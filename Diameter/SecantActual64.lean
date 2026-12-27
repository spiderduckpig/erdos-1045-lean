module

public import Diameter.Defs
public import Diameter.SecantReduction
public import Diameter.SecantWon64
public import Diameter.SecantFinal64

/-!
# The global maximum at order 64

The stationary reference is the unique optimizer up to the prescribed
motion and permutation.
-/

@[expose] public section

namespace Erdos1045.Secant.Order64

open Stationary.Order64 (root)
open Stationary (points)

theorem selected_result : Word.Description (m := 32) (points root) :=
  result Stationary.Order64.reference rfl

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 64 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 64 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 64), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 64 : ℝ) < Real.log (M 64 / (64:ℝ)^64) ∧
    Real.log (M 64 / (64:ℝ)^64) < (GridTrial.target 64 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order64.reference rfl

theorem selected_decimal :
    0.25266337675209916114 < Real.log (M 64 / (64:ℝ)^64) ∧
    Real.log (M 64 / (64:ℝ)^64) < 0.25266337675209916115 := by
  have h := selected_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

theorem classified : Classified 32 :=
  ⟨Stationary.Order64.reference, selected_result⟩

theorem extend_through (h : Through 31) : Through 32 :=
  Through.next_order h classified

end Erdos1045.Secant.Order64
