module

public import Diameter.WordLowRegion14
public import Diameter.SecantLow14
import Diameter.BuildAfterStationarySelected54

/-!
# The maximum and all optimizers at order 14

The diameter matching reduces the comparison to nine word orbits.
The surviving orbit is represented by the isolated stationary polygon.
-/

@[expose] public section

namespace Erdos1045.Secant.Order14

open Stationary.Order14 (root)
open Stationary (points)

theorem result : Word.Description (m := 7) (points root) :=
  Word.description14 Cone.Low.noLong14 Word.region14 winner (fun _ hc => loser hc)

theorem optimal : Optimal (points root) := result.optimal

theorem exact_value :
    M 14 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  result.value.trans (Δ_eq_prod _)

theorem classification (z : Fin 14 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 14), Word.Motion (z ∘ e) (points root) :=
  result.unique z

theorem log_bounds :
    (Stationary.Order14.target : ℝ) < Real.log (M 14 / (14 : ℝ)^14) ∧
    Real.log (M 14 / (14 : ℝ)^14) < (Stationary.Order14.target : ℝ) + 1/10^20 := by
  rw [show M 14 = Δ (points root) from result.value]
  exact Stationary.Order14.value_bounds

theorem log_decimal :
    0.23589097319761237642 < Real.log (M 14 / (14 : ℝ)^14) ∧
    Real.log (M 14 / (14 : ℝ)^14) < 0.23589097319761237643 := by
  have h := log_bounds
  norm_num [Stationary.Order14.target] at h ⊢
  exact h

end Erdos1045.Secant.Order14
