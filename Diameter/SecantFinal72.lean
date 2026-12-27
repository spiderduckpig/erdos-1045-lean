module

public import Diameter.Defs
public import Diameter.SecantClose72
public import Diameter.WordNarrowGrid

/-!
# Classification from the balanced orbit at order 72
-/

@[expose] public section

namespace Erdos1045.Secant.Order72

open Stationary (points)

theorem result (r : Stationary.Selected 36) (he : r.center = Stationary.Order72.center) : Word.Description (m := 36) (points r.root) :=
  Word.description_finite (by decide : 17 ≤ 36) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 36) (he : r.center = Stationary.Order72.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 36) (he : r.center = Stationary.Order72.center) :
    M 72 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 36) (he : r.center = Stationary.Order72.center) (z : Fin 72 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 72), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 36) (he : r.center = Stationary.Order72.center) :
    (GridTrial.target 72 : ℝ) < Real.log (M 72 / (72 : ℝ)^72) ∧
    Real.log (M 72 / (72 : ℝ)^72) < (GridTrial.target 72 : ℝ) + 1/10^20 := by
  rw [show M 72 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*36:ℕ):ℝ) = (72:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order72
