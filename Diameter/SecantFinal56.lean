module

public import Diameter.Defs
public import Diameter.SecantClose56
public import Diameter.RegularFurther

/-!
# Classification from the balanced orbit at order 56
-/

@[expose] public section

namespace Erdos1045.Secant.Order56

open Stationary (points)

theorem result (r : Stationary.Selected 28) (he : r.center = Stationary.Order56.center) : Word.Description (m := 28) (points r.root) :=
  Word.description_further (by decide : 24 ≤ 28) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 28) (he : r.center = Stationary.Order56.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 28) (he : r.center = Stationary.Order56.center) :
    M 56 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 28) (he : r.center = Stationary.Order56.center) (z : Fin 56 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 56), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 28) (he : r.center = Stationary.Order56.center) :
    (GridTrial.target 56 : ℝ) < Real.log (M 56 / (56 : ℝ)^56) ∧
    Real.log (M 56 / (56 : ℝ)^56) < (GridTrial.target 56 : ℝ) + 1/10^20 := by
  rw [show M 56 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*28:ℕ):ℝ) = (56:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order56
