module

public import Diameter.Defs
public import Diameter.SecantClose58
public import Diameter.RegularFurther

/-!
# Classification from the balanced orbit at order 58
-/

@[expose] public section

namespace Erdos1045.Secant.Order58

open Stationary (points)

theorem result (r : Stationary.Selected 29) (he : r.center = Stationary.Order58.center) : Word.Description (m := 29) (points r.root) :=
  Word.description_further (by decide : 24 ≤ 29) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 29) (he : r.center = Stationary.Order58.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 29) (he : r.center = Stationary.Order58.center) :
    M 58 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 29) (he : r.center = Stationary.Order58.center) (z : Fin 58 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 58), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 29) (he : r.center = Stationary.Order58.center) :
    (GridTrial.target 58 : ℝ) < Real.log (M 58 / (58 : ℝ)^58) ∧
    Real.log (M 58 / (58 : ℝ)^58) < (GridTrial.target 58 : ℝ) + 1/10^20 := by
  rw [show M 58 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*29:ℕ):ℝ) = (58:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order58
