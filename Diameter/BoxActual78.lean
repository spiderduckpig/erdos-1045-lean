module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon78
public import Diameter.FiltersDecisionD
public import Diameter.FiltersReverseD
public import Diameter.BoxSamplesD
public import Diameter.IntervalScoresD
public import Diameter.IntervalPotentialProofD
public import Diameter.FourierReplay70
public import Diameter.IntervalProofE
public import Diameter.ProjectionPSDRowsD

/-!
# The optimizer at order 78

Only the estimates for half-order 39 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order78

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 39 :=
  Cone.Selection.of_tables (rs := reps39)
    (single_of_checks (by decide) gridCheck39 accurate39 limit39 (by decide +kernel) treeCheck39)
    filtered39 (by decide +kernel) GridModel.gap39 Box.Cert.pv39
    Potential.ready39 Potential.check39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 39 ∧ Word.GridRegion 39 :=
  Word.local_of_replay (m := 39) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 39) (by decide) Filters.gridCheck39 (by decide +kernel))
    Spectral.Prices.replay78 Cone.Plain.PSD.check78 GridAngle.Ticks.middle78

theorem selected_result : Word.Description (m := 39) (points Stationary.Order78.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 39) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order78.root) :=
  selected_result.optimal

theorem selected_value :
    M 78 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order78.root i - points Stationary.Order78.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 78 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 78),
      Word.Motion (z ∘ e) (points Stationary.Order78.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 78 : ℝ) < Real.log (M 78 / (78 : ℝ)^78) ∧
    Real.log (M 78 / (78 : ℝ)^78) < (GridTrial.target 78 : ℝ) + 1/10^20 := by
  rw [show M 78 = Δ (points Stationary.Order78.root) from selected_result.value]
  have hv := Stationary.Order78.reference.log_bounds
  rw [show ((2 * 39 : ℕ) : ℝ) = (78 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 78 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 25 25 25 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 78) //
      Word.SameDistances (points Stationary.Order78.root)
        ((points Stationary.Order78.root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25510569756603917950 : ℝ) / 10^20 < Real.log (M 78 / (78 : ℝ)^78) ∧
    Real.log (M 78 / (78 : ℝ)^78) < (25510569756603917951 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 78 : ℝ) + 1 / 10^20 = (25510569756603917951 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 78 : ℝ) = (25510569756603917950 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 39 :=
  ⟨Stationary.Order78.reference, selected_result⟩

theorem extend_through (h : Through 38) : Through 39 :=
  Through.next_order h classified

end Erdos1045.Secant.Order78
