module

public import Diameter.Defs
public import Diameter.SecantClose60
public import Diameter.RegularFurther

/-!
# Classification from the balanced orbit at order 60
-/

@[expose] public section

namespace Erdos1045.Secant.Order60

open Stationary (points)

theorem result (r : Stationary.Selected 30) (he : r.center = Stationary.Order60.center) : Word.Description (m := 30) (points r.root) :=
  Word.description_further (by decide : 24 ≤ 30) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 30) (he : r.center = Stationary.Order60.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 30) (he : r.center = Stationary.Order60.center) :
    M 60 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 30) (he : r.center = Stationary.Order60.center) (z : Fin 60 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 60), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 30) (he : r.center = Stationary.Order60.center) :
    (GridTrial.target 60 : ℝ) < Real.log (M 60 / (60 : ℝ)^60) ∧
    Real.log (M 60 / (60 : ℝ)^60) < (GridTrial.target 60 : ℝ) + 1/10^20 := by
  rw [show M 60 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*30:ℕ):ℝ) = (60:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order60
