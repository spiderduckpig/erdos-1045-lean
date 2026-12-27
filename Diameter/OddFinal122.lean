module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.OddLocal122
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon122
public import Diameter.FiltersDecisionI
public import Diameter.FiltersReverseI
public import Diameter.BoxSamplesI
public import Diameter.IntervalScoresI
public import Diameter.IntervalPotentialProofI

/-!
# The optimizer at order 122

Only the estimates for half-order 61 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order122

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 61 :=
  Cone.Selection.of_tables (rs := reps61)
    (single_of_checks (by decide) gridCheck61 accurate61 limit61 (by decide +kernel) treeCheck61)
    filtered61 (by decide +kernel) GridModel.gap61 Box.Cert.pv61
    Potential.ready61 Potential.check61

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 61 ∧ Word.GridRegion 61 :=
  Word.local_of_node_replay (m := 61) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 61) (by decide) Filters.gridCheck61 (by decide +kernel))
    replay_scalar replay_matrix replay_angles replay_nodes

theorem selected_result : Word.Description (m := 61) (points Stationary.Order122.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 61) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order122.root) :=
  selected_result.optimal

theorem selected_value :
    M 122 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order122.root i - points Stationary.Order122.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 122 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 122),
      Word.Motion (z ∘ e) (points Stationary.Order122.root) :=
  selected_result.unique z

/-- Under the diameter bound the product is sharp exactly on the stated orbit. -/
theorem selected_sharp (z : Fin 122 → ℂ) (hz : ∀ i j, ‖z i - z j‖ ≤ 2) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) ≤
      (∏ i, ∏ j ∈ Finset.Iio i, ‖points Stationary.Order122.root i - points Stationary.Order122.root j‖ ^ 2) ∧
    ((∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) =
      (∏ i, ∏ j ∈ Finset.Iio i, ‖points Stationary.Order122.root i - points Stationary.Order122.root j‖ ^ 2) ↔
      ∃ e : Equiv.Perm (Fin 122), Word.Motion (z ∘ e) (points Stationary.Order122.root)) := by
  rw [← selected_value, ← selected_classification z]
  have hf : Feasible z := hz
  exact ⟨Δ_le_M hf, fun he => ⟨hf, he⟩, fun ho => ho.2⟩

theorem selected_bounds :
    (GridTrial.target 122 : ℝ) < Real.log (M 122 / (122 : ℝ)^122) ∧
    Real.log (M 122 / (122 : ℝ)^122) < (GridTrial.target 122 : ℝ) + 1/10^20 := by
  rw [show M 122 = Δ (points Stationary.Order122.root) from selected_result.value]
  have hv := Stationary.Order122.reference.log_bounds
  rw [show ((2 * 61 : ℕ) : ℝ) = (122 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 122 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 39 41 39 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 122) //
      Word.SameDistances (points Stationary.Order122.root)
        ((points Stationary.Order122.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25779701205077905393 : ℝ) / 10^20 < Real.log (M 122 / (122 : ℝ)^122) ∧
    Real.log (M 122 / (122 : ℝ)^122) < (25779701205077905394 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 122 : ℝ) + 1 / 10^20 = (25779701205077905394 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 122 : ℝ) = (25779701205077905393 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 61 :=
  ⟨Stationary.Order122.reference, selected_result⟩

theorem extend_through (h : Through 60) : Through 61 :=
  Through.next_order h classified

end Erdos1045.Secant.Order122
