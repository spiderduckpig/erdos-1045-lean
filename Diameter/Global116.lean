module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon116
public import Diameter.FiltersDecisionH
public import Diameter.FiltersReverseH
public import Diameter.BoxSamplesH
public import Diameter.IntervalScoresH
public import Diameter.IntervalPotentialProofH
public import Diameter.FourierReplay110
public import Diameter.IntervalProofI
public import Diameter.ProjectionPSDRowsH

/-!
# The optimizer at order 116

Only the estimates for half-order 58 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order116

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 58 :=
  Cone.Selection.of_tables (rs := reps58)
    (single_of_checks (by decide) gridCheck58 accurate58 limit58 (by decide +kernel) treeCheck58)
    filtered58 (by decide +kernel) GridModel.gap58 Box.Cert.pv58
    Potential.ready58 Potential.check58

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 58 ∧ Word.GridRegion 58 :=
  Word.local_of_replay (m := 58) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 58) (by decide) Filters.gridCheck58 (by decide +kernel))
    Spectral.Prices.replay116 Cone.Plain.PSD.check116 GridAngle.Ticks.middle116

theorem selected_result : Word.Description (m := 58) (points Stationary.Order116.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 58) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order116.root) :=
  selected_result.optimal

theorem selected_value :
    M 116 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order116.root i - points Stationary.Order116.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 116 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 116),
      Word.Motion (z ∘ e) (points Stationary.Order116.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 116 : ℝ) < Real.log (M 116 / (116 : ℝ)^116) ∧
    Real.log (M 116 / (116 : ℝ)^116) < (GridTrial.target 116 : ℝ) + 1/10^20 := by
  rw [show M 116 = Δ (points Stationary.Order116.root) from selected_result.value]
  have hv := Stationary.Order116.reference.log_bounds
  rw [show ((2 * 58 : ℕ) : ℝ) = (116 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 116 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 37 39 37 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 116) //
      Word.SameDistances (points Stationary.Order116.root)
        ((points Stationary.Order116.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25746260636254012546 : ℝ) / 10^20 < Real.log (M 116 / (116 : ℝ)^116) ∧
    Real.log (M 116 / (116 : ℝ)^116) < (25746260636254012547 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 116 : ℝ) + 1 / 10^20 = (25746260636254012547 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 116 : ℝ) = (25746260636254012546 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 58 :=
  ⟨Stationary.Order116.reference, selected_result⟩

theorem extend_through (h : Through 57) : Through 58 :=
  Through.next_order h classified

end Erdos1045.Secant.Order116
