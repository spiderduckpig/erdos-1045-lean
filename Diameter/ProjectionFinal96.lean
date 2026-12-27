module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon96
public import Diameter.FiltersDecisionF
public import Diameter.FiltersReverseF
public import Diameter.BoxSamplesF
public import Diameter.IntervalScoresF
public import Diameter.IntervalPotentialProofF
public import Diameter.ProjectionReplay96

/-!
# The optimizer at order 96

Only the estimates for half-order 48 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order96

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 48 :=
  Cone.Selection.of_tables (rs := reps48)
    (single_of_checks (by decide) gridCheck48 accurate48 limit48 (by decide +kernel) treeCheck48)
    filtered48 (by decide +kernel) GridModel.gap48 Box.Cert.pv48
    Potential.ready48 Potential.check48

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 48 ∧ Word.GridRegion 48 :=
  Word.local_of_replay (m := 48) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 48) (by decide) Filters.gridCheck48 (by decide +kernel))
    rectangle_check matrix_check angle_check

theorem selected_result : Word.Description (m := 48) (points Stationary.Order96.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 48) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order96.root) :=
  selected_result.optimal

theorem selected_value :
    M 96 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order96.root i - points Stationary.Order96.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 96 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 96),
      Word.Motion (z ∘ e) (points Stationary.Order96.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 96 : ℝ) < Real.log (M 96 / (96 : ℝ)^96) ∧
    Real.log (M 96 / (96 : ℝ)^96) < (GridTrial.target 96 : ℝ) + 1/10^20 := by
  rw [show M 96 = Δ (points Stationary.Order96.root) from selected_result.value]
  have hv := Stationary.Order96.reference.log_bounds
  rw [show ((2 * 48 : ℕ) : ℝ) = (96 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 96 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 31 31 31 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 96) //
      Word.SameDistances (points Stationary.Order96.root)
        ((points Stationary.Order96.root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25654927067301003744 : ℝ) / 10^20 < Real.log (M 96 / (96 : ℝ)^96) ∧
    Real.log (M 96 / (96 : ℝ)^96) < (25654927067301003745 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 96 : ℝ) + 1 / 10^20 = (25654927067301003745 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 96 : ℝ) = (25654927067301003744 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

/-- A direct comparison for every feasible tuple, with no ordering or gauge hypothesis. -/
theorem global_comparison {z : Fin 96 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points Stationary.Order96.root) ∧
    (Δ z = Δ (points Stationary.Order96.root) ↔
      ∃ e : Equiv.Perm (Fin 96), Word.Motion (z ∘ e) (points Stationary.Order96.root)) := by
  rw [selected_optimal.2, ← selected_classification]
  exact ⟨Δ_le_M hz, fun he => ⟨hz, he⟩, fun ho => ho.2⟩

theorem selected_strict {z : Fin 96 → ℂ} (hz : Feasible z)
    (hn : ∀ e : Equiv.Perm (Fin 96), ¬ Word.Motion (z ∘ e) (points Stationary.Order96.root)) :
    Δ z < Δ (points Stationary.Order96.root) := by
  obtain ⟨hb, he⟩ := global_comparison hz
  exact lt_of_le_of_ne hb (fun h => (he.mp h).elim hn)

theorem classified : Classified 48 :=
  ⟨Stationary.Order96.reference, selected_result⟩

theorem extend_through (h : Through 47) : Through 48 :=
  Through.next_order h classified

end Erdos1045.Secant.Order96
