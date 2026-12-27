module

public import Diameter.Defs
public import Diameter.SecantClose24
public import Diameter.BoxGridJoint
public import Diameter.MatrixJoint24
public import Diameter.StationaryValue24
import Diameter.BuildAfterRegularClose20

/-!
# The maximum and all optimizers at order 24
-/

@[expose] public section

namespace Erdos1045.Secant.Order24

open Stationary.Order24 (root)
open Stationary (points)

theorem result : Word.Description (m := 12) (points root) := by
  apply Box.description_of_joint_checked (by decide : 11 ≤ 12) (by decide : 12 ≤ 16) winner
    SecantMatrix.Joint.Order24.valid
  intro code hc
  exact loser (List.mem_filter.mp hc).1

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 24 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 24 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 24), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds : (GridTrial.target 24 : ℝ) < Real.log (M 24 / (24 : ℝ)^24) ∧
    Real.log (M 24 / (24 : ℝ)^24) < (GridTrial.target 24 : ℝ) + 1/10^20 := by
  rw [show M 24 = Δ (points root) from result.value]
  exact Stationary.Order24.value_bounds

theorem log_decimal :
    0.24851448891794636088 < Real.log (M 24 / (24:ℝ)^24) ∧
    Real.log (M 24 / (24:ℝ)^24) < 0.24851448891794636089 := by
  have h := log_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

end Erdos1045.Secant.Order24
