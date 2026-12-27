module

public import Diameter.Defs
public import Diameter.RegularComparison20
public import Diameter.RegularLocal
public import Diameter.ConeSubsetBest
public import Diameter.StationaryValue20
import Diameter.BuildAfterSecantFinal26

/-!
# The maximum and all optimizers at order 20
-/

@[expose] public section

namespace Erdos1045.Secant.Order20

open Stationary.Order20 (root)
open Stationary (points)

theorem description : Word.Description (m := 10) (points root) := by
  obtain ⟨hl, hr⟩ := Word.local_target (by decide : 8 ≤ 10) (by decide)
    (Cone.subset_best (by decide) (by decide))
  exact description_of_grid (hl.noLong (by decide) (by decide)) hr

theorem result : Word.Description (m := 10) (points root) := description

theorem optimal : Optimal (points root) :=
  description.optimal

theorem optimal_iff (z : Fin 20 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 20), Word.Motion (z ∘ e) (points root) :=
  description.unique z

theorem maximum :
    M 20 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  description.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 20 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 20), Word.Motion (z ∘ e) (points root) :=
  optimal_iff z

theorem exact_value :
    M 20 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  maximum

theorem log_bounds :
    (GridTrial.target 20 : ℝ) < Real.log (M 20 / (20:ℝ)^20) ∧
    Real.log (M 20 / (20:ℝ)^20) < (GridTrial.target 20 : ℝ) + 1/10^20 := by
  rw [show M 20 = Δ (points root) from description.value]
  exact Stationary.Order20.value_bounds

theorem log_decimal :
    0.24025938431273026653 < Real.log (M 20 / (20:ℝ)^20) ∧
    Real.log (M 20 / (20:ℝ)^20) < 0.24025938431273026654 := by
  have h := log_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

end Erdos1045.Secant.Order20
