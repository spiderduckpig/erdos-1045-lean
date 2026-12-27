module

public import Diameter.Defs
public import Diameter.RegularComparison22
public import Diameter.RegularLocal
public import Diameter.ConeSubsetBest
public import Diameter.SecantJoint
public import Diameter.MatrixJoint22
public import Diameter.StationaryValue22
import Diameter.BuildAfterSecantRange44

/-!
# The maximum and all optimizers at order 22
-/

@[expose] public section

namespace Erdos1045.Secant.Order22

open Stationary.Order22 (root)
open Stationary (points)

theorem description : Word.Description (m := 11) (points root) := by
  obtain ⟨hl, hr⟩ := Word.local_target (by decide : 8 ≤ 11) (by decide)
    (Cone.subset_best (by decide) (by decide))
  exact description_of_grid (hl.noLong (by decide) (by decide)) hr
    (fun _ _ hz ht => Secant.joint_exclusion (by decide : 11 ≤ 11) (by decide)
      SecantMatrix.Joint.Order22.valid hz ht)

theorem result : Word.Description (m := 11) (points root) := description

theorem optimal : Optimal (points root) :=
  description.optimal

theorem optimal_iff (z : Fin 22 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 22), Word.Motion (z ∘ e) (points root) :=
  description.unique z

theorem maximum :
    M 22 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  description.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 22 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 22), Word.Motion (z ∘ e) (points root) :=
  optimal_iff z

theorem exact_value :
    M 22 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  maximum

theorem log_bounds :
    (GridTrial.target 22 : ℝ) < Real.log (M 22 / (22:ℝ)^22) ∧
    Real.log (M 22 / (22:ℝ)^22) < (GridTrial.target 22 : ℝ) + 1/10^20 := by
  rw [show M 22 = Δ (points root) from description.value]
  exact Stationary.Order22.value_bounds

theorem log_decimal :
    0.24070869205207308479 < Real.log (M 22 / (22:ℝ)^22) ∧
    Real.log (M 22 / (22:ℝ)^22) < 0.24070869205207308480 := by
  have h := log_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

end Erdos1045.Secant.Order22
