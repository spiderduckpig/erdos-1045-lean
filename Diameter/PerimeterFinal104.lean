module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.PerimeterLocal
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon104
public import Diameter.FiltersDecisionG
public import Diameter.FiltersFast
public import Diameter.BoxSamplesG
public import Diameter.IntervalScore
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected

/-!
# The optimizer at order 104

Only the estimates for half-order 52 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order104

open Stationary (points)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_replay_cert : Spectral.Prices.replay 104 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_psd_cert : Cone.Plain.PSD.check 104 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_middle_cert : GridAngle.Ticks.Verified 104 := by decide +kernel

open Filters in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem grid_reverse_cert : reverseCheck 52 reps52 prices52 1835815 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem selection : Cone.Selection 52 :=
  Cone.Selection.of_tables (rs := reps52)
    (single_of_checks (by decide) gridCheck52 accurate52 limit52 (by decide +kernel) treeCheck52)
    (fun hi x hx hL => reverseCheck_sound accurate52 limit52 grid_reverse_cert hi x hx hL)
    (by decide +kernel)
    (GridModel.gap_of_check (by decide) gridCheck52 (by decide +kernel))
    Box.Cert.pv52 ⟨grid52, by decide +kernel, gridCheck52⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 52 ∧ Word.GridRegion 52 :=
  Word.perimeter_local (m := 52) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 52) (by decide) Filters.gridCheck52 (by decide +kernel))
    grid_replay_cert grid_psd_cert grid_middle_cert

theorem selected_result : Word.Description (m := 52) (points Stationary.Order104.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 52) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order104.root) :=
  selected_result.optimal

theorem selected_value :
    M 104 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order104.root i - points Stationary.Order104.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 104 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 104),
      Word.Motion (z ∘ e) (points Stationary.Order104.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 104 : ℝ) < Real.log (M 104 / (104 : ℝ)^104) ∧
    Real.log (M 104 / (104 : ℝ)^104) < (GridTrial.target 104 : ℝ) + 1/10^20 := by
  rw [show M 104 = Δ (points Stationary.Order104.root) from selected_result.value]
  have hv := Stationary.Order104.reference.log_bounds
  rw [show ((2 * 52 : ℕ) : ℝ) = (104 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 104 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 33 35 33 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 104) //
      Word.SameDistances (points Stationary.Order104.root)
        ((points Stationary.Order104.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25670107330484427805 : ℝ) / 10^20 < Real.log (M 104 / (104 : ℝ)^104) ∧
    Real.log (M 104 / (104 : ℝ)^104) < (25670107330484427806 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 104 : ℝ) + 1 / 10^20 = (25670107330484427806 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 104 : ℝ) = (25670107330484427805 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 52 :=
  ⟨Stationary.Order104.reference, selected_result⟩

theorem extend_through (h : Through 51) : Through 52 :=
  Through.next_order h classified

end Erdos1045.Secant.Order104
