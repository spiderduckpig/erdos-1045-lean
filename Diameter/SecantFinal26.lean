module

public import Diameter.Defs
public import Diameter.SecantClose26
public import Diameter.BoxGridJoint
public import Diameter.MatrixJoint26
public import Diameter.StationaryValue26

/-!
# The maximum and all optimizers at order 26
-/

@[expose] public section

namespace Erdos1045.Secant.Order26

open Stationary.Order26 (root)
open Stationary (points)

theorem result : Word.Description (m := 13) (points root) := by
  apply Box.description_of_joint_checked (by decide : 11 ≤ 13) (by decide : 13 ≤ 16) winner
    SecantMatrix.Joint.Order26.valid
  intro code hc
  exact loser (List.mem_filter.mp hc).1

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 26 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 26 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 26), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds : (GridTrial.target 26 : ℝ) < Real.log (M 26 / (26 : ℝ)^26) ∧
    Real.log (M 26 / (26 : ℝ)^26) < (GridTrial.target 26 : ℝ) + 1/10^20 := by
  rw [show M 26 = Δ (points root) from result.value]
  exact Stationary.Order26.value_bounds

theorem log_decimal :
    0.24322037779718734568 < Real.log (M 26 / (26:ℝ)^26) ∧
    Real.log (M 26 / (26:ℝ)^26) < 0.24322037779718734569 := by
  have h := log_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

end Erdos1045.Secant.Order26
