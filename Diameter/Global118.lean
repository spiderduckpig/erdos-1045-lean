module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon118
public import Diameter.FiltersDecisionH
public import Diameter.FiltersReverseH
public import Diameter.BoxSamplesH
public import Diameter.IntervalScoresH
public import Diameter.IntervalPotentialProofH
public import Diameter.FourierReplay118
public import Diameter.IntervalProofI
public import Diameter.ProjectionPSDRowsH

/-!
# The optimizer at order 118

Only the estimates for half-order 59 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order118

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 59 :=
  Cone.Selection.of_tables (rs := reps59)
    (single_of_checks (by decide) gridCheck59 accurate59 limit59 (by decide +kernel) treeCheck59)
    filtered59 (by decide +kernel) GridModel.gap59 Box.Cert.pv59
    Potential.ready59 Potential.check59

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 59 ∧ Word.GridRegion 59 :=
  Word.local_of_replay (m := 59) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 59) (by decide) Filters.gridCheck59 (by decide +kernel))
    Spectral.Prices.replay118 Cone.Plain.PSD.check118 GridAngle.Ticks.middle118

theorem selected_result : Word.Description (m := 59) (points Stationary.Order118.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 59) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order118.root) :=
  selected_result.optimal

theorem selected_value :
    M 118 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order118.root i - points Stationary.Order118.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 118 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 118),
      Word.Motion (z ∘ e) (points Stationary.Order118.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 118 : ℝ) < Real.log (M 118 / (118 : ℝ)^118) ∧
    Real.log (M 118 / (118 : ℝ)^118) < (GridTrial.target 118 : ℝ) + 1/10^20 := by
  rw [show M 118 = Δ (points Stationary.Order118.root) from selected_result.value]
  have hv := Stationary.Order118.reference.log_bounds
  rw [show ((2 * 59 : ℕ) : ℝ) = (118 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 118 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 39 37 39 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 118) //
      Word.SameDistances (points Stationary.Order118.root)
        ((points Stationary.Order118.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25757232736262825007 : ℝ) / 10^20 < Real.log (M 118 / (118 : ℝ)^118) ∧
    Real.log (M 118 / (118 : ℝ)^118) < (25757232736262825008 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 118 : ℝ) + 1 / 10^20 = (25757232736262825008 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 118 : ℝ) = (25757232736262825007 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 59 :=
  ⟨Stationary.Order118.reference, selected_result⟩

theorem extend_through (h : Through 58) : Through 59 :=
  Through.next_order h classified

end Erdos1045.Secant.Order118
