module

public import Diameter.Defs
public import Diameter.StationaryAccepted102
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.FiltersDecisionG
public import Diameter.FiltersReverseG
public import Diameter.BoxSamplesG
public import Diameter.IntervalScoresG
public import Diameter.IntervalPotentialProofG
public import Diameter.FourierReplay102
public import Diameter.IntervalProofG
public import Diameter.ProjectionPSDRowsF

/-!
# The optimizer at order 102

The score bound restricts every maximizer to the finite region.
There the improvement test selects a single balanced orbit, and the
comparison at the isolated stationary root gives the equality case.
-/

@[expose] public section

namespace Erdos1045.Secant.Order102

open Stationary (points)
open Stationary.Order102 (root)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 51 :=
  Cone.Selection.of_tables (rs := reps51)
    (single_of_checks (by decide) gridCheck51 accurate51 limit51 (by decide +kernel) treeCheck51)
    filtered51 (by decide +kernel) GridModel.gap51 Box.Cert.pv51
    Potential.ready51 Potential.check51

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 51 ∧ Word.GridRegion 51 :=
  Word.local_of_replay (m := 51) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 51) (by decide) Filters.gridCheck51 (by decide +kernel))
    Spectral.Prices.replay102 Cone.Plain.PSD.check102 GridAngle.Ticks.middle102

theorem selected_result : Word.Description (m := 51) (points root) := by
  obtain ⟨h, hr⟩ := localization
  exact Word.description_secant (m := 51) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 102 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 102 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 102), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem of_solution {y : Stationary.State 102}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode Stationary.Order102.center) (1/10^23))
    (hk : Stationary.kkt (Word.endpoints (Word.canonical 51)) (regular 102) y = 0) :
    Word.Description (m := 51) (points y) := by
  rw [Stationary.Order102.reference.unique y hy hk]
  exact selected_result

theorem global_comparison {z : Fin 102 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points root) ∧
    (Δ z = Δ (points root) ↔ ∃ e : Equiv.Perm (Fin 102), Word.Motion (z ∘ e) (points root)) := by
  rw [selected_optimal.2, ← selected_classification]
  exact ⟨Δ_le_M hz, fun he => ⟨hz,he⟩, fun ho => ho.2⟩

theorem selected_strict {z : Fin 102 → ℂ} (hz : Feasible z)
    (hn : ∀ e : Equiv.Perm (Fin 102), ¬ Word.Motion (z ∘ e) (points root)) :
    Δ z < Δ (points root) := by
  obtain ⟨hb, he⟩ := global_comparison hz
  exact lt_of_le_of_ne hb (fun h => (he.mp h).elim hn)

theorem optimal_graph {z : Fin 102 → ℂ} (h : Optimal z) :
    Word.ThreeLeaf z 33 33 33 :=
  selected_result.graph_of_optimal h

theorem selected_rotation : Word.ThirdTurn (m := 51) (points root) :=
  selected_result.rotation (by decide)

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 102) //
      Word.SameDistances (points root) ((points root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_bounds :
    (GridTrial.target 102 : ℝ) < Real.log (M 102 / (102:ℝ)^102) ∧
    Real.log (M 102 / (102:ℝ)^102) < (GridTrial.target 102 : ℝ) + 1/10^20 := by
  rw [show M 102 = Δ (points root) from selected_result.value]
  exact Stationary.Order102.value_bounds

theorem selected_numeric_bounds :
    (25695034090763068195 : ℝ) / 10^20 < Real.log (M 102 / (102:ℝ)^102) ∧
    Real.log (M 102 / (102:ℝ)^102) < (25695034090763068196 : ℝ) / 10^20 := by
  have hl : (GridTrial.target 102 : ℝ) = (25695034090763068195 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hu : (GridTrial.target 102 : ℝ) + 1 / 10^20 = (25695034090763068196 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem selected_log_digits :
    ⌊Real.log (M 102 / (102:ℝ)^102) * 10^20⌋₊ = 25695034090763068195 := by
  rw [show M 102 = Δ (points root) from selected_result.value]
  exact Stationary.Order102.selected_digits

theorem classified : Classified 51 :=
  ⟨Stationary.Order102.reference, selected_result⟩

theorem extend_through (h : Through 50) : Through 51 :=
  Through.next_order h classified

end Erdos1045.Secant.Order102
