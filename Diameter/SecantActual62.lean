module

public import Diameter.Defs
public import Diameter.SecantReduction
public import Diameter.MatrixSelected62
public import Diameter.MatrixReplay62
public import Diameter.SecantFinal62

/-!
# The global maximum at order 62

The classification is for arbitrary optimal configurations. The second
proof of existence applies the general reduction to the two certificates
joined at the selected stationary center.
-/

@[expose] public section

namespace Erdos1045.Secant.Order62

open Stationary.Order62 (root)
open Stationary (points)

theorem selected_result : Word.Description (m := 31) (points root) :=
  result Stationary.Order62.reference rfl

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 62 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 62 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 62), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 62 : ℝ) < Real.log (M 62 / (62:ℝ)^62) ∧
    Real.log (M 62 / (62:ℝ)^62) < (GridTrial.target 62 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order62.reference rfl

theorem selected_decimal :
    0.25239669128684917267 < Real.log (M 62 / (62:ℝ)^62) ∧
    Real.log (M 62 / (62:ℝ)^62) < 0.25239669128684917268 := by
  have h := selected_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

theorem classified : Classified 31 :=
  SecantMatrix.Root62.accepted.classified (by decide) (by decide)

theorem replayed :
    Replay.Accepted (Stationary.Proposal.choose 31 (by decide) (by decide)) :=
  Replay.Data.accepted (a := Replay.data62) (by decide)
    SecantMatrix.Root62.comparison ⟨Stationary.Order62.reference, rfl⟩

theorem classified_via_test : Classified 31 :=
  replayed.classified (by decide) (by decide)

theorem extend_through (h : Through 30) : Through 31 :=
  Through.next_order h classified

end Erdos1045.Secant.Order62
