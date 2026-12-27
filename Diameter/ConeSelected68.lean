module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon68
public import Diameter.FiltersDecisionC
public import Diameter.FiltersReverseC
public import Diameter.BoxSamplesC
public import Diameter.IntervalScoresC
public import Diameter.IntervalPotentialProofC
public import Diameter.FourierReplay
public import Diameter.IntervalFast
public import Diameter.ProjectionPSDCheck

/-!
# The optimizer at order 68

Only the estimates for half-order 34 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order68

open Stationary (points)

/- The scalar comparison on this order's full rectangular grid. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem spectral_checked : Spectral.Prices.replay 68 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem psd_checked : Cone.Plain.PSD.check 68 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem middle_checked : GridAngle.Ticks.Verified 68 := by decide +kernel

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 34 :=
  Cone.Selection.of_tables (rs := reps34)
    (single_of_checks (by decide) gridCheck34 accurate34 limit34 (by decide +kernel) treeCheck34)
    filtered34 (by decide +kernel) GridModel.gap34 Box.Cert.pv34
    Potential.ready34 Potential.check34

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 34 ∧ Word.GridRegion 34 :=
  Word.local_of_replay (m := 34) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 34) (by decide) Filters.gridCheck34 (by decide +kernel))
    spectral_checked psd_checked middle_checked

theorem selected_result : Word.Description (m := 34) (points Stationary.Order68.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 34) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order68.root) :=
  selected_result.optimal

theorem selected_value :
    M 68 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order68.root i - points Stationary.Order68.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 68 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 68),
      Word.Motion (z ∘ e) (points Stationary.Order68.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 68 : ℝ) < Real.log (M 68 / (68 : ℝ)^68) ∧
    Real.log (M 68 / (68 : ℝ)^68) < (GridTrial.target 68 : ℝ) + 1/10^20 := by
  rw [show M 68 = Δ (points Stationary.Order68.root) from selected_result.value]
  have hv := Stationary.Order68.reference.log_bounds
  rw [show ((2 * 34 : ℕ) : ℝ) = (68 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 68 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 21 23 21 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 68) //
      Word.SameDistances (points Stationary.Order68.root)
        ((points Stationary.Order68.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25324731370823147398 : ℝ) / 10^20 < Real.log (M 68 / (68 : ℝ)^68) ∧
    Real.log (M 68 / (68 : ℝ)^68) < (25324731370823147399 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 68 : ℝ) + 1 / 10^20 = (25324731370823147399 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 68 : ℝ) = (25324731370823147398 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 34 :=
  ⟨Stationary.Order68.reference, selected_result⟩

theorem extend_through (h : Through 33) : Through 34 :=
  Through.next_order h classified

end Erdos1045.Secant.Order68
