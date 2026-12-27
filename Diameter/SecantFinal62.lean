module

public import Diameter.Defs
public import Diameter.SecantClose62
public import Diameter.WordNarrowGrid

/-!
# Classification from the balanced orbit at order 62
-/

@[expose] public section

namespace Erdos1045.Secant.Order62

open Stationary (points)

theorem result (r : Stationary.Selected 31) (he : r.center = Stationary.Order62.center) : Word.Description (m := 31) (points r.root) :=
  Word.description_finite (by decide : 17 ≤ 31) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 31) (he : r.center = Stationary.Order62.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 31) (he : r.center = Stationary.Order62.center) :
    M 62 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 31) (he : r.center = Stationary.Order62.center) (z : Fin 62 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 62), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 31) (he : r.center = Stationary.Order62.center) :
    (GridTrial.target 62 : ℝ) < Real.log (M 62 / (62 : ℝ)^62) ∧
    Real.log (M 62 / (62 : ℝ)^62) < (GridTrial.target 62 : ℝ) + 1/10^20 := by
  rw [show M 62 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*31:ℕ):ℝ) = (62:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order62
