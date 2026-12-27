module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.PerimeterLocal
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon82
public import Diameter.FiltersDecisionE
public import Diameter.FiltersFast
public import Diameter.BoxSamplesE
public import Diameter.IntervalScore
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected

/-!
# The optimizer at order 82

Only the estimates for half-order 41 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order82

open Stationary (points)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_replay_cert : Spectral.Prices.replay 82 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_psd_cert : Cone.Plain.PSD.check 82 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_middle_cert : GridAngle.Ticks.Verified 82 := by decide +kernel

open Filters in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_reverse_cert : reverseCheck 41 reps41 prices41 1148899 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem selection : Cone.Selection 41 :=
  Cone.Selection.of_tables (rs := reps41)
    (single_of_checks (by decide) gridCheck41 accurate41 limit41 (by decide +kernel) treeCheck41)
    (fun hi x hx hL => reverseCheck_sound accurate41 limit41 grid_reverse_cert hi x hx hL)
    (by decide +kernel)
    (GridModel.gap_of_check (by decide) gridCheck41 (by decide +kernel))
    Box.Cert.pv41 ⟨grid41, by decide +kernel, gridCheck41⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 41 ∧ Word.GridRegion 41 :=
  Word.perimeter_local (m := 41) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 41) (by decide) Filters.gridCheck41 (by decide +kernel))
    grid_replay_cert grid_psd_cert grid_middle_cert

theorem selected_result : Word.Description (m := 41) (points Stationary.Order82.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 41) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order82.root) :=
  selected_result.optimal

theorem selected_value :
    M 82 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order82.root i - points Stationary.Order82.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 82 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 82),
      Word.Motion (z ∘ e) (points Stationary.Order82.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 82 : ℝ) < Real.log (M 82 / (82 : ℝ)^82) ∧
    Real.log (M 82 / (82 : ℝ)^82) < (GridTrial.target 82 : ℝ) + 1/10^20 := by
  rw [show M 82 = Δ (points Stationary.Order82.root) from selected_result.value]
  have hv := Stationary.Order82.reference.log_bounds
  rw [show ((2 * 41 : ℕ) : ℝ) = (82 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 82 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 27 25 27 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 82) //
      Word.SameDistances (points Stationary.Order82.root)
        ((points Stationary.Order82.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25485028561100795213 : ℝ) / 10^20 < Real.log (M 82 / (82 : ℝ)^82) ∧
    Real.log (M 82 / (82 : ℝ)^82) < (25485028561100795214 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 82 : ℝ) + 1 / 10^20 = (25485028561100795214 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 82 : ℝ) = (25485028561100795213 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 41 :=
  ⟨Stationary.Order82.reference, selected_result⟩

theorem extend_through (h : Through 40) : Through 41 :=
  Through.next_order h classified

end Erdos1045.Secant.Order82
