module

public import Diameter.Defs
public import Diameter.SecantClose52
public import Diameter.RegularFurther

/-!
# Classification from the balanced orbit at order 52
-/

@[expose] public section

namespace Erdos1045.Secant.Order52

open Stationary (points)

theorem result (r : Stationary.Selected 26) (he : r.center = Stationary.Order52.center) : Word.Description (m := 26) (points r.root) :=
  Word.description_further (by decide : 24 ≤ 26) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 26) (he : r.center = Stationary.Order52.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 26) (he : r.center = Stationary.Order52.center) :
    M 52 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 26) (he : r.center = Stationary.Order52.center) (z : Fin 52 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 52), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 26) (he : r.center = Stationary.Order52.center) :
    (GridTrial.target 52 : ℝ) < Real.log (M 52 / (52 : ℝ)^52) ∧
    Real.log (M 52 / (52 : ℝ)^52) < (GridTrial.target 52 : ℝ) + 1/10^20 := by
  rw [show M 52 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*26:ℕ):ℝ) = (52:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order52
