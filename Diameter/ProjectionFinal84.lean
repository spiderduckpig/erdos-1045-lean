module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon84
public import Diameter.FiltersDecisionE
public import Diameter.FiltersReverseE
public import Diameter.BoxSamplesE
public import Diameter.IntervalScoresE
public import Diameter.IntervalPotentialProofE
public import Diameter.ProjectionReplay84

/-!
# The optimizer at order 84

Only the estimates for half-order 42 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order84

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 42 :=
  Cone.Selection.of_tables (rs := reps42)
    (single_of_checks (by decide) gridCheck42 accurate42 limit42 (by decide +kernel) treeCheck42)
    filtered42 (by decide +kernel) GridModel.gap42 Box.Cert.pv42
    Potential.ready42 Potential.check42

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 42 ∧ Word.GridRegion 42 :=
  Word.local_of_replay (m := 42) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 42) (by decide) Filters.gridCheck42 (by decide +kernel))
    rectangle_check matrix_check angle_check

theorem selected_result : Word.Description (m := 42) (points Stationary.Order84.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 42) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order84.root) :=
  selected_result.optimal

theorem selected_value :
    M 84 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order84.root i - points Stationary.Order84.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 84 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 84),
      Word.Motion (z ∘ e) (points Stationary.Order84.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 84 : ℝ) < Real.log (M 84 / (84 : ℝ)^84) ∧
    Real.log (M 84 / (84 : ℝ)^84) < (GridTrial.target 84 : ℝ) + 1/10^20 := by
  rw [show M 84 = Δ (points Stationary.Order84.root) from selected_result.value]
  have hv := Stationary.Order84.reference.log_bounds
  rw [show ((2 * 42 : ℕ) : ℝ) = (84 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 84 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 27 27 27 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 84) //
      Word.SameDistances (points Stationary.Order84.root)
        ((points Stationary.Order84.root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25563206620943980304 : ℝ) / 10^20 < Real.log (M 84 / (84 : ℝ)^84) ∧
    Real.log (M 84 / (84 : ℝ)^84) < (25563206620943980305 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 84 : ℝ) + 1 / 10^20 = (25563206620943980305 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 84 : ℝ) = (25563206620943980304 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

/-- A direct comparison for every feasible tuple, with no ordering or gauge hypothesis. -/
theorem global_comparison {z : Fin 84 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points Stationary.Order84.root) ∧
    (Δ z = Δ (points Stationary.Order84.root) ↔
      ∃ e : Equiv.Perm (Fin 84), Word.Motion (z ∘ e) (points Stationary.Order84.root)) := by
  rw [selected_optimal.2, ← selected_classification]
  exact ⟨Δ_le_M hz, fun he => ⟨hz, he⟩, fun ho => ho.2⟩

theorem selected_strict {z : Fin 84 → ℂ} (hz : Feasible z)
    (hn : ∀ e : Equiv.Perm (Fin 84), ¬ Word.Motion (z ∘ e) (points Stationary.Order84.root)) :
    Δ z < Δ (points Stationary.Order84.root) := by
  obtain ⟨hb, he⟩ := global_comparison hz
  exact lt_of_le_of_ne hb (fun h => (he.mp h).elim hn)

theorem classified : Classified 42 :=
  ⟨Stationary.Order84.reference, selected_result⟩

theorem extend_through (h : Through 41) : Through 42 :=
  Through.next_order h classified

end Erdos1045.Secant.Order84
