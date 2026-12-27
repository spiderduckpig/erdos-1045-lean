module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon76
public import Diameter.FiltersDecisionD
public import Diameter.FiltersReverseD
public import Diameter.BoxSamplesD
public import Diameter.IntervalScoresD
public import Diameter.IntervalPotentialProofD
public import Diameter.FourierReplay
public import Diameter.IntervalFast
public import Diameter.ProjectionPSDCheck

/-!
# The optimizer at order 76

Only the estimates for half-order 38 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order76

open Stationary (points)

/- Only the three numerical rows for the chosen order are required. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem spectral_checked : Spectral.Prices.replay 76 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem psd_checked : Cone.Plain.PSD.check 76 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem middle_checked : GridAngle.Ticks.Verified 76 := by decide +kernel

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 38 :=
  Cone.Selection.of_tables (rs := reps38)
    (single_of_checks (by decide) gridCheck38 accurate38 limit38 (by decide +kernel) treeCheck38)
    filtered38 (by decide +kernel) GridModel.gap38 Box.Cert.pv38
    Potential.ready38 Potential.check38

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 38 ∧ Word.GridRegion 38 :=
  Word.local_of_replay (m := 38) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 38) (by decide) Filters.gridCheck38 (by decide +kernel))
    spectral_checked psd_checked middle_checked

theorem selected_result : Word.Description (m := 38) (points Stationary.Order76.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 38) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order76.root) :=
  selected_result.optimal

theorem selected_value :
    M 76 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order76.root i - points Stationary.Order76.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 76 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 76),
      Word.Motion (z ∘ e) (points Stationary.Order76.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 76 : ℝ) < Real.log (M 76 / (76 : ℝ)^76) ∧
    Real.log (M 76 / (76 : ℝ)^76) < (GridTrial.target 76 : ℝ) + 1/10^20 := by
  rw [show M 76 = Δ (points Stationary.Order76.root) from selected_result.value]
  have hv := Stationary.Order76.reference.log_bounds
  rw [show ((2 * 38 : ℕ) : ℝ) = (76 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 76 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 25 23 25 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 76) //
      Word.SameDistances (points Stationary.Order76.root)
        ((points Stationary.Order76.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25420805986916299916 : ℝ) / 10^20 < Real.log (M 76 / (76 : ℝ)^76) ∧
    Real.log (M 76 / (76 : ℝ)^76) < (25420805986916299917 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 76 : ℝ) + 1 / 10^20 = (25420805986916299917 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 76 : ℝ) = (25420805986916299916 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 38 :=
  ⟨Stationary.Order76.reference, selected_result⟩

theorem extend_through (h : Through 37) : Through 38 :=
  Through.next_order h classified

end Erdos1045.Secant.Order76
