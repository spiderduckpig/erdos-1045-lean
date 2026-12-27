module

public import Diameter.Defs
public import Diameter.SecantClose28
public import Diameter.BoxGridJoint
public import Diameter.MatrixJoint28
public import Diameter.StationaryValue28

/-!
# The maximum and all optimizers at order 28
-/

@[expose] public section

namespace Erdos1045.Secant.Order28

open Stationary.Order28 (root)
open Stationary (points)

theorem result : Word.Description (m := 14) (points root) := by
  apply Box.description_of_joint_checked (by decide : 11 ≤ 14) (by decide : 14 ≤ 16) winner
    SecantMatrix.Joint.Order28.valid
  intro code hc
  exact loser (List.mem_filter.mp hc).1

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 28 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 28 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 28), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds : (GridTrial.target 28 : ℝ) < Real.log (M 28 / (28 : ℝ)^28) ∧
    Real.log (M 28 / (28 : ℝ)^28) < (GridTrial.target 28 : ℝ) + 1/10^20 := by
  rw [show M 28 = Δ (points root) from result.value]
  exact Stationary.Order28.value_bounds

theorem log_decimal :
    0.24372709421241837683 < Real.log (M 28 / (28:ℝ)^28) ∧
    Real.log (M 28 / (28:ℝ)^28) < 0.24372709421241837684 := by
  have h := log_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

end Erdos1045.Secant.Order28
