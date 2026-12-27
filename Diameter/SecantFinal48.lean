module

public import Diameter.Defs
public import Diameter.SecantClose48
public import Diameter.RegularFurther

/-!
# Classification from the balanced orbit at order 48
-/

@[expose] public section

namespace Erdos1045.Secant.Order48

open Stationary (points)

theorem result (r : Stationary.Selected 24) (he : r.center = Stationary.Order48.center) : Word.Description (m := 24) (points r.root) :=
  Word.description_further (by decide : 24 ≤ 24) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 24) (he : r.center = Stationary.Order48.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 24) (he : r.center = Stationary.Order48.center) :
    M 48 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 24) (he : r.center = Stationary.Order48.center) (z : Fin 48 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 48), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 24) (he : r.center = Stationary.Order48.center) :
    (GridTrial.target 48 : ℝ) < Real.log (M 48 / (48 : ℝ)^48) ∧
    Real.log (M 48 / (48 : ℝ)^48) < (GridTrial.target 48 : ℝ) + 1/10^20 := by
  rw [show M 48 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*24:ℕ):ℝ) = (48:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order48
