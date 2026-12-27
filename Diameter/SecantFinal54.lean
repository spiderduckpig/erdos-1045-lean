module

public import Diameter.Defs
public import Diameter.SecantClose54
public import Diameter.RegularFurther

/-!
# Classification from the balanced orbit at order 54
-/

@[expose] public section

namespace Erdos1045.Secant.Order54

open Stationary (points)

theorem result (r : Stationary.Selected 27) (he : r.center = Stationary.Order54.center) : Word.Description (m := 27) (points r.root) :=
  Word.description_further (by decide : 24 ≤ 27) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 27) (he : r.center = Stationary.Order54.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 27) (he : r.center = Stationary.Order54.center) :
    M 54 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 27) (he : r.center = Stationary.Order54.center) (z : Fin 54 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 54), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 27) (he : r.center = Stationary.Order54.center) :
    (GridTrial.target 54 : ℝ) < Real.log (M 54 / (54 : ℝ)^54) ∧
    Real.log (M 54 / (54 : ℝ)^54) < (GridTrial.target 54 : ℝ) + 1/10^20 := by
  rw [show M 54 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*27:ℕ):ℝ) = (54:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order54
