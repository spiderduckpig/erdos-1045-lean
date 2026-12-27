module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon98
public import Diameter.FiltersDecisionF
public import Diameter.FiltersReverseF
public import Diameter.BoxSamplesF
public import Diameter.IntervalScoresF
public import Diameter.IntervalPotentialProofF
public import Diameter.FourierReplay92
public import Diameter.IntervalProofG
public import Diameter.ProjectionPSDRowsE

/-!
# The optimizer at order 98

Only the estimates for half-order 49 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order98

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 49 :=
  Cone.Selection.of_tables (rs := reps49)
    (single_of_checks (by decide) gridCheck49 accurate49 limit49 (by decide +kernel) treeCheck49)
    filtered49 (by decide +kernel) GridModel.gap49 Box.Cert.pv49
    Potential.ready49 Potential.check49

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 49 ∧ Word.GridRegion 49 :=
  Word.local_of_replay (m := 49) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 49) (by decide) Filters.gridCheck49 (by decide +kernel))
    Spectral.Prices.replay98 Cone.Plain.PSD.check98 GridAngle.Ticks.middle98

theorem selected_result : Word.Description (m := 49) (points Stationary.Order98.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 49) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order98.root) :=
  selected_result.optimal

theorem selected_value :
    M 98 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order98.root i - points Stationary.Order98.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 98 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 98),
      Word.Motion (z ∘ e) (points Stationary.Order98.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 98 : ℝ) < Real.log (M 98 / (98 : ℝ)^98) ∧
    Real.log (M 98 / (98 : ℝ)^98) < (GridTrial.target 98 : ℝ) + 1/10^20 := by
  rw [show M 98 = Δ (points Stationary.Order98.root) from selected_result.value]
  have hv := Stationary.Order98.reference.log_bounds
  rw [show ((2 * 49 : ℕ) : ℝ) = (98 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 98 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 31 33 31 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 98) //
      Word.SameDistances (points Stationary.Order98.root)
        ((points Stationary.Order98.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25626494045532367455 : ℝ) / 10^20 < Real.log (M 98 / (98 : ℝ)^98) ∧
    Real.log (M 98 / (98 : ℝ)^98) < (25626494045532367456 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 98 : ℝ) + 1 / 10^20 = (25626494045532367456 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 98 : ℝ) = (25626494045532367455 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 49 :=
  ⟨Stationary.Order98.reference, selected_result⟩

theorem extend_through (h : Through 48) : Through 49 :=
  Through.next_order h classified

end Erdos1045.Secant.Order98
