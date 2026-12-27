module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.PerimeterLocal
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon120
public import Diameter.FiltersDecisionH
public import Diameter.FiltersFast
public import Diameter.BoxSamplesH
public import Diameter.IntervalScore
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected

/-!
# The optimizer at order 120

Only the estimates for half-order 60 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order120

open Stationary (points)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_replay_cert : Spectral.Prices.replay 120 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_psd_cert : Cone.Plain.PSD.check 120 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_middle_cert : GridAngle.Ticks.Verified 120 := by decide +kernel

open Filters in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_reverse_cert : reverseCheck 60 reps60 prices60 2430412 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem selection : Cone.Selection 60 :=
  Cone.Selection.of_tables (rs := reps60)
    (single_of_checks (by decide) gridCheck60 accurate60 limit60 (by decide +kernel) treeCheck60)
    (fun hi x hx hL => reverseCheck_sound accurate60 limit60 grid_reverse_cert hi x hx hL)
    (by decide +kernel)
    (GridModel.gap_of_check (by decide) gridCheck60 (by decide +kernel))
    Box.Cert.pv60 ⟨grid60, by decide +kernel, gridCheck60⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 60 ∧ Word.GridRegion 60 :=
  Word.perimeter_local (m := 60) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 60) (by decide) Filters.gridCheck60 (by decide +kernel))
    grid_replay_cert grid_psd_cert grid_middle_cert

theorem selected_result : Word.Description (m := 60) (points Stationary.Order120.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 60) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order120.root) :=
  selected_result.optimal

theorem selected_value :
    M 120 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order120.root i - points Stationary.Order120.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 120 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 120),
      Word.Motion (z ∘ e) (points Stationary.Order120.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 120 : ℝ) < Real.log (M 120 / (120 : ℝ)^120) ∧
    Real.log (M 120 / (120 : ℝ)^120) < (GridTrial.target 120 : ℝ) + 1/10^20 := by
  rw [show M 120 = Δ (points Stationary.Order120.root) from selected_result.value]
  have hv := Stationary.Order120.reference.log_bounds
  rw [show ((2 * 60 : ℕ) : ℝ) = (120 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 120 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 39 39 39 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 120) //
      Word.SameDistances (points Stationary.Order120.root)
        ((points Stationary.Order120.root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25797217222082674700 : ℝ) / 10^20 < Real.log (M 120 / (120 : ℝ)^120) ∧
    Real.log (M 120 / (120 : ℝ)^120) < (25797217222082674701 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 120 : ℝ) + 1 / 10^20 = (25797217222082674701 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 120 : ℝ) = (25797217222082674700 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 60 :=
  ⟨Stationary.Order120.reference, selected_result⟩

theorem extend_through (h : Through 59) : Through 60 :=
  Through.next_order h classified

end Erdos1045.Secant.Order120
