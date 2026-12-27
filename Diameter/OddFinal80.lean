module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.OddLocal80
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon80
public import Diameter.FiltersDecisionD
public import Diameter.FiltersReverseD
public import Diameter.BoxSamplesD
public import Diameter.IntervalScoresD
public import Diameter.IntervalPotentialProofD

/-!
# The optimizer at order 80

Only the estimates for half-order 40 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order80

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 40 :=
  Cone.Selection.of_tables (rs := reps40)
    (single_of_checks (by decide) gridCheck40 accurate40 limit40 (by decide +kernel) treeCheck40)
    filtered40 (by decide +kernel) GridModel.gap40 Box.Cert.pv40
    Potential.ready40 Potential.check40

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 40 ∧ Word.GridRegion 40 :=
  Word.local_of_node_replay (m := 40) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 40) (by decide) Filters.gridCheck40 (by decide +kernel))
    replay_scalar replay_matrix replay_angles replay_nodes

theorem selected_result : Word.Description (m := 40) (points Stationary.Order80.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 40) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order80.root) :=
  selected_result.optimal

theorem selected_value :
    M 80 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order80.root i - points Stationary.Order80.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 80 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 80),
      Word.Motion (z ∘ e) (points Stationary.Order80.root) :=
  selected_result.unique z

/-- Under the diameter bound the product is sharp exactly on the stated orbit. -/
theorem selected_sharp (z : Fin 80 → ℂ) (hz : ∀ i j, ‖z i - z j‖ ≤ 2) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) ≤
      (∏ i, ∏ j ∈ Finset.Iio i, ‖points Stationary.Order80.root i - points Stationary.Order80.root j‖ ^ 2) ∧
    ((∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) =
      (∏ i, ∏ j ∈ Finset.Iio i, ‖points Stationary.Order80.root i - points Stationary.Order80.root j‖ ^ 2) ↔
      ∃ e : Equiv.Perm (Fin 80), Word.Motion (z ∘ e) (points Stationary.Order80.root)) := by
  rw [← selected_value, ← selected_classification z]
  have hf : Feasible z := hz
  exact ⟨Δ_le_M hf, fun he => ⟨hf, he⟩, fun ho => ho.2⟩

theorem selected_bounds :
    (GridTrial.target 80 : ℝ) < Real.log (M 80 / (80 : ℝ)^80) ∧
    Real.log (M 80 / (80 : ℝ)^80) < (GridTrial.target 80 : ℝ) + 1/10^20 := by
  rw [show M 80 = Δ (points Stationary.Order80.root) from selected_result.value]
  have hv := Stationary.Order80.reference.log_bounds
  rw [show ((2 * 40 : ℕ) : ℝ) = (80 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 80 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 25 27 25 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 80) //
      Word.SameDistances (points Stationary.Order80.root)
        ((points Stationary.Order80.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25465965523608732390 : ℝ) / 10^20 < Real.log (M 80 / (80 : ℝ)^80) ∧
    Real.log (M 80 / (80 : ℝ)^80) < (25465965523608732391 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 80 : ℝ) + 1 / 10^20 = (25465965523608732391 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 80 : ℝ) = (25465965523608732390 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 40 :=
  ⟨Stationary.Order80.reference, selected_result⟩

theorem extend_through (h : Through 39) : Through 40 :=
  Through.next_order h classified

end Erdos1045.Secant.Order80
