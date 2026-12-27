module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon70
public import Diameter.FiltersDecisionC
public import Diameter.FiltersReverseC
public import Diameter.BoxSamplesC
public import Diameter.IntervalScoresC
public import Diameter.IntervalPotentialProofC
public import Diameter.FourierReplay
public import Diameter.IntervalFast
public import Diameter.ProjectionPSDCheck

/-!
# The optimizer at order 70

Only the estimates for half-order 35 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order70

open Stationary (points)

/- The scalar comparison on this order's full rectangular grid. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem spectral_checked : Spectral.Prices.replay 70 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem psd_checked : Cone.Plain.PSD.check 70 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem middle_checked : GridAngle.Ticks.Verified 70 := by decide +kernel

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 35 :=
  Cone.Selection.of_tables (rs := reps35)
    (single_of_checks (by decide) gridCheck35 accurate35 limit35 (by decide +kernel) treeCheck35)
    filtered35 (by decide +kernel) GridModel.gap35 Box.Cert.pv35
    Potential.ready35 Potential.check35

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 35 ∧ Word.GridRegion 35 :=
  Word.local_of_replay (m := 35) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 35) (by decide) Filters.gridCheck35 (by decide +kernel))
    spectral_checked psd_checked middle_checked

theorem selected_result : Word.Description (m := 35) (points Stationary.Order70.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 35) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order70.root) :=
  selected_result.optimal

theorem selected_value :
    M 70 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order70.root i - points Stationary.Order70.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 70 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 70),
      Word.Motion (z ∘ e) (points Stationary.Order70.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 70 : ℝ) < Real.log (M 70 / (70 : ℝ)^70) ∧
    Real.log (M 70 / (70 : ℝ)^70) < (GridTrial.target 70 : ℝ) + 1/10^20 := by
  rw [show M 70 = Δ (points Stationary.Order70.root) from selected_result.value]
  have hv := Stationary.Order70.reference.log_bounds
  rw [show ((2 * 35 : ℕ) : ℝ) = (70 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 70 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 23 21 23 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 70) //
      Word.SameDistances (points Stationary.Order70.root)
        ((points Stationary.Order70.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25348460513644412308 : ℝ) / 10^20 < Real.log (M 70 / (70 : ℝ)^70) ∧
    Real.log (M 70 / (70 : ℝ)^70) < (25348460513644412309 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 70 : ℝ) + 1 / 10^20 = (25348460513644412309 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 70 : ℝ) = (25348460513644412308 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 35 :=
  ⟨Stationary.Order70.reference, selected_result⟩

theorem extend_through (h : Through 34) : Through 35 :=
  Through.next_order h classified

end Erdos1045.Secant.Order70
