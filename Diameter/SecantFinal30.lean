module

public import Diameter.Defs
public import Diameter.SecantClose30
public import Diameter.BoxGridJoint
public import Diameter.MatrixJoint30
public import Diameter.StationaryValue30

/-!
# The maximum and all optimizers at order 30
-/

@[expose] public section

namespace Erdos1045.Secant.Order30

open Stationary.Order30 (root)
open Stationary (points)

theorem result : Word.Description (m := 15) (points root) := by
  apply Box.description_of_joint_checked (by decide : 11 ≤ 15) (by decide : 15 ≤ 16) winner
    SecantMatrix.Joint.Order30.valid
  intro code hc
  exact loser (List.mem_filter.mp hc).1

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 30 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 30 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 30), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds : (GridTrial.target 30 : ℝ) < Real.log (M 30 / (30 : ℝ)^30) ∧
    Real.log (M 30 / (30 : ℝ)^30) < (GridTrial.target 30 : ℝ) + 1/10^20 := by
  rw [show M 30 = Δ (points root) from result.value]
  exact Stationary.Order30.value_bounds

theorem log_decimal :
    0.24891186830607802797 < Real.log (M 30 / (30:ℝ)^30) ∧
    Real.log (M 30 / (30:ℝ)^30) < 0.24891186830607802798 := by
  have h := log_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

end Erdos1045.Secant.Order30
