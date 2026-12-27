module

public import Diameter.Defs
public import Diameter.SecantClose50
public import Diameter.RegularFurther

/-!
# Classification from the balanced orbit at order 50
-/

@[expose] public section

namespace Erdos1045.Secant.Order50

open Stationary (points)

theorem result (r : Stationary.Selected 25) (he : r.center = Stationary.Order50.center) : Word.Description (m := 25) (points r.root) :=
  Word.description_further (by decide : 24 ≤ 25) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 25) (he : r.center = Stationary.Order50.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 25) (he : r.center = Stationary.Order50.center) :
    M 50 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 25) (he : r.center = Stationary.Order50.center) (z : Fin 50 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 50), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 25) (he : r.center = Stationary.Order50.center) :
    (GridTrial.target 50 : ℝ) < Real.log (M 50 / (50 : ℝ)^50) ∧
    Real.log (M 50 / (50 : ℝ)^50) < (GridTrial.target 50 : ℝ) + 1/10^20 := by
  rw [show M 50 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*25:ℕ):ℝ) = (50:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order50
