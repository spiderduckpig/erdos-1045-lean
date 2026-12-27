module

public import Diameter.Defs
public import Diameter.SecantClose64
public import Diameter.WordNarrowGrid

/-!
# Classification from the balanced orbit at order 64
-/

@[expose] public section

namespace Erdos1045.Secant.Order64

open Stationary (points)

theorem result (r : Stationary.Selected 32) (he : r.center = Stationary.Order64.center) : Word.Description (m := 32) (points r.root) :=
  Word.description_finite (by decide : 17 ≤ 32) (by decide) (winner r he)

theorem optimal (r : Stationary.Selected 32) (he : r.center = Stationary.Order64.center) : Optimal (points r.root) := (result r he).optimal

theorem exact_value (r : Stationary.Selected 32) (he : r.center = Stationary.Order64.center) :
    M 64 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points r.root i - points r.root j‖ ^ 2 :=
  (result r he).value.trans (Δ_eq_prod _)

theorem classification (r : Stationary.Selected 32) (he : r.center = Stationary.Order64.center) (z : Fin 64 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 64), Word.Motion (z ∘ e) (points r.root) :=
  (result r he).unique z

theorem log_bounds (r : Stationary.Selected 32) (he : r.center = Stationary.Order64.center) :
    (GridTrial.target 64 : ℝ) < Real.log (M 64 / (64 : ℝ)^64) ∧
    Real.log (M 64 / (64 : ℝ)^64) < (GridTrial.target 64 : ℝ) + 1/10^20 := by
  rw [show M 64 = Δ (points r.root) from (result r he).value]
  have hv := r.log_bounds
  rw [show ((2*32:ℕ):ℝ) = (64:ℝ) by norm_num] at hv
  exact hv

end Erdos1045.Secant.Order64
