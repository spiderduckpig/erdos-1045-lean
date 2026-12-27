module

public import Diameter.WordLowRegion12
public import Diameter.SecantLow12
import Diameter.BuildAfterWordFinal14

/-!
# The maximum and all optimizers at order 12

The diameter matching reduces the comparison to five word orbits.
The surviving orbit is represented by the isolated stationary polygon.
-/

@[expose] public section

namespace Erdos1045.Secant.Order12

open Stationary.Order12 (root)
open Stationary (points)

theorem result : Word.Description (m := 6) (points root) :=
  Word.description12 Cone.Low.noLong12 Word.region12 winner (fun _ hc => loser hc)

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 12 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 12 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 12), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds :
    (Stationary.Order12.target : ℝ) < Real.log (M 12 / (12 : ℝ)^12) ∧
    Real.log (M 12 / (12 : ℝ)^12) < (Stationary.Order12.target : ℝ) + 1/10^20 := by
  rw [show M 12 = Δ (points root) from result.value]
  exact Stationary.Order12.value_bounds

theorem log_decimal :
    0.25474947068830149339 < Real.log (M 12 / (12 : ℝ)^12) ∧
    Real.log (M 12 / (12 : ℝ)^12) < 0.25474947068830149340 := by
  have h := log_bounds
  norm_num [Stationary.Order12.target] at h ⊢
  exact h

end Erdos1045.Secant.Order12
