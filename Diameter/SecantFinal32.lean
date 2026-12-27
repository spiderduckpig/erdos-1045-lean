module

public import Diameter.Defs
public import Diameter.SecantClose32
public import Diameter.BoxGridJoint
public import Diameter.MatrixJoint32
public import Diameter.StationaryValue32

/-!
# The maximum and all optimizers at order 32
-/

@[expose] public section

namespace Erdos1045.Secant.Order32

open Stationary.Order32 (root)
open Stationary (points)

theorem result : Word.Description (m := 16) (points root) := by
  apply Box.description_of_joint_checked (by decide : 11 ≤ 16) (by decide : 16 ≤ 16) winner
    SecantMatrix.Joint.Order32.valid
  intro code hc
  exact loser (List.mem_filter.mp hc).1

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 32 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 32 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 32), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds : (GridTrial.target 32 : ℝ) < Real.log (M 32 / (32 : ℝ)^32) ∧
    Real.log (M 32 / (32 : ℝ)^32) < (GridTrial.target 32 : ℝ) + 1/10^20 := by
  rw [show M 32 = Δ (points root) from result.value]
  exact Stationary.Order32.value_bounds

theorem log_decimal :
    0.24553130181410711399 < Real.log (M 32 / (32:ℝ)^32) ∧
    Real.log (M 32 / (32:ℝ)^32) < 0.24553130181410711400 := by
  have h := log_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

end Erdos1045.Secant.Order32
