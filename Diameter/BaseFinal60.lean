module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.SecantDispatchBase
public import Diameter.SecantFinal60
public import Diameter.SecantWon60

/-!
# The optimizer at order 60

The isolated root supplies the stationary selection at its certified
center. The finite geometric reduction then applies to every optimizer.
-/

@[expose] public section

namespace Erdos1045.Secant.Order60

open Stationary (points)

theorem selected_result : Word.Description (m := 30) (points Stationary.Order60.root) :=
  result Stationary.Order60.reference rfl

theorem selected_optimal : Optimal (points Stationary.Order60.root) :=
  selected_result.optimal

theorem selected_value :
    M 60 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order60.root i - points Stationary.Order60.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 60 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 60), Word.Motion (z ∘ e) (points Stationary.Order60.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 60 : ℝ) < Real.log (M 60 / (60 : ℝ)^60) ∧
    Real.log (M 60 / (60 : ℝ)^60) < (GridTrial.target 60 : ℝ) + 1/10^20 :=
  log_bounds Stationary.Order60.reference rfl

theorem optimal_graph {z : Fin 60 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 19 19 19 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 60) //
      Word.SameDistances (points Stationary.Order60.root)
        ((points Stationary.Order60.root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25318256005841920709 : ℝ) / 10^20 < Real.log (M 60 / (60 : ℝ)^60) ∧
    Real.log (M 60 / (60 : ℝ)^60) < (25318256005841920710 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 60 : ℝ) + 1 / 10^20 = (25318256005841920710 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 60 : ℝ) = (25318256005841920709 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 30 :=
  ⟨Stationary.Order60.reference, selected_result⟩

theorem extend_through (h : Through 29) : Through 30 :=
  Through.next_order h classified

end Erdos1045.Secant.Order60
