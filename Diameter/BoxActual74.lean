module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon74
public import Diameter.FiltersDecisionD
public import Diameter.FiltersReverseD
public import Diameter.BoxSamplesD
public import Diameter.IntervalScoresD
public import Diameter.IntervalPotentialProofD
public import Diameter.FourierReplay70
public import Diameter.IntervalProofD
public import Diameter.ProjectionPSDRowsC

/-!
# The optimizer at order 74

Only the estimates for half-order 37 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order74

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 37 :=
  Cone.Selection.of_tables (rs := reps37)
    (single_of_checks (by decide) gridCheck37 accurate37 limit37 (by decide +kernel) treeCheck37)
    filtered37 (by decide +kernel) GridModel.gap37 Box.Cert.pv37
    Potential.ready37 Potential.check37

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 37 ∧ Word.GridRegion 37 :=
  Word.local_of_replay (m := 37) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 37) (by decide) Filters.gridCheck37 (by decide +kernel))
    Spectral.Prices.replay74 Cone.Plain.PSD.check74 GridAngle.Ticks.middle74

theorem selected_result : Word.Description (m := 37) (points Stationary.Order74.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 37) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order74.root) :=
  selected_result.optimal

theorem selected_value :
    M 74 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order74.root i - points Stationary.Order74.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 74 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 74),
      Word.Motion (z ∘ e) (points Stationary.Order74.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 74 : ℝ) < Real.log (M 74 / (74 : ℝ)^74) ∧
    Real.log (M 74 / (74 : ℝ)^74) < (GridTrial.target 74 : ℝ) + 1/10^20 := by
  rw [show M 74 = Δ (points Stationary.Order74.root) from selected_result.value]
  have hv := Stationary.Order74.reference.log_bounds
  rw [show ((2 * 37 : ℕ) : ℝ) = (74 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 74 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 23 25 23 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 74) //
      Word.SameDistances (points Stationary.Order74.root)
        ((points Stationary.Order74.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25399589215289924143 : ℝ) / 10^20 < Real.log (M 74 / (74 : ℝ)^74) ∧
    Real.log (M 74 / (74 : ℝ)^74) < (25399589215289924144 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 74 : ℝ) + 1 / 10^20 = (25399589215289924144 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 74 : ℝ) = (25399589215289924143 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 37 :=
  ⟨Stationary.Order74.reference, selected_result⟩

theorem extend_through (h : Through 36) : Through 37 :=
  Through.next_order h classified

end Erdos1045.Secant.Order74
