module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon112
public import Diameter.FiltersDecisionH
public import Diameter.FiltersReverseH
public import Diameter.BoxSamplesH
public import Diameter.IntervalScoresH
public import Diameter.IntervalPotentialProofH
public import Diameter.FiltersReplay112

/-!
# The global comparison at order 112

The finite sign test bounds the best score on the regular grid. This
gives the localization budgets. Applying the same test inside the
resulting region selects a single orbit. The stationary comparison
then decides equality on that orbit.
-/

@[expose] public section

namespace Erdos1045.Secant.Order112

open Stationary (points)
open Stationary.Order112 (root)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 56 :=
  Cone.Selection.of_tables (rs := reps56)
    (single_of_checks (by decide) gridCheck56 accurate56 limit56 (by decide +kernel) treeCheck56)
    filtered56 (by decide +kernel) GridModel.gap56 Box.Cert.pv56
    Potential.ready56 Potential.check56

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 56 ∧ Word.GridRegion 56 :=
  Word.local_of_replay (m := 56) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 56) (by decide) Filters.gridCheck56 (by decide +kernel))
    rectangle_check matrix_check angle_check

theorem selected_result : Word.Description (m := 56) (points root) := by
  obtain ⟨h, hr⟩ := localization
  exact Word.description_secant (m := 56) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 112 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 112 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 112), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_comparison {z : Fin 112 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points root) ∧
      (Δ z = Δ (points root) ↔ ∃ e : Equiv.Perm (Fin 112), Word.Motion (z ∘ e) (points root)) := by
  refine ⟨(Δ_le_M hz).trans_eq selected_result.value, ?_⟩
  exact ⟨fun he => (selected_classification z).mp ⟨hz, he.trans selected_result.value.symm⟩,
    fun he => ((selected_classification z).mpr he).2.trans selected_result.value⟩

theorem selected_bounds :
    (GridTrial.target 112 : ℝ) < Real.log (M 112 / (112:ℝ)^112) ∧
    Real.log (M 112 / (112:ℝ)^112) < (GridTrial.target 112 : ℝ) + 1/10^20 := by
  rw [show M 112 = Δ (points root) from selected_result.value]
  have h := Stationary.Order112.reference.log_bounds
  rw [show ((2 * 56 : ℕ) : ℝ) = (112 : ℝ) by norm_num] at h
  exact h

theorem selected_decimal :
    0.25721784042460392736 < Real.log (M 112 / (112:ℝ)^112) ∧
    Real.log (M 112 / (112:ℝ)^112) < 0.25721784042460392737 := by
  have h := selected_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

theorem optimal_graph {z : Fin 112 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 37 35 37 :=
  selected_result.graph_of_optimal h

theorem selected_reflection : Word.Reflection (m := 56) (points root) :=
  selected_result.reflection

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 112) // Word.SameDistances (points root) (points root ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem classified : Classified 56 :=
  ⟨Stationary.Order112.reference, selected_result⟩

theorem extend_through (h : Through 55) : Through 56 :=
  Through.next_order h classified

end Erdos1045.Secant.Order112
