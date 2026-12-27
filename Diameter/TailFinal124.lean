module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon124
public import Diameter.FiltersDecisionI
public import Diameter.FiltersReverseI
public import Diameter.BoxSamplesI
public import Diameter.IntervalScoresI
public import Diameter.IntervalPotentialProofI
public import Diameter.FourierReplay118
public import Diameter.IntervalProofJ
public import Diameter.ProjectionPSDRowsI

/-!
# The optimizer at order 124

Only the estimates for half-order 62 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order124

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 62 :=
  Cone.Selection.of_tables (rs := reps62)
    (single_of_checks (by decide) gridCheck62 accurate62 limit62 (by decide +kernel) treeCheck62)
    filtered62 (by decide +kernel) GridModel.gap62 Box.Cert.pv62
    Potential.ready62 Potential.check62

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 62 ∧ Word.GridRegion 62 :=
  Word.local_of_replay (m := 62) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 62) (by decide) Filters.gridCheck62 (by decide +kernel))
    Spectral.Prices.replay124 Cone.Plain.PSD.check124 GridAngle.Ticks.middle124

theorem selected_result : Word.Description (m := 62) (points Stationary.Order124.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 62) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order124.root) :=
  selected_result.optimal

theorem selected_value :
    M 124 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order124.root i - points Stationary.Order124.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 124 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 124),
      Word.Motion (z ∘ e) (points Stationary.Order124.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 124 : ℝ) < Real.log (M 124 / (124 : ℝ)^124) ∧
    Real.log (M 124 / (124 : ℝ)^124) < (GridTrial.target 124 : ℝ) + 1/10^20 := by
  rw [show M 124 = Δ (points Stationary.Order124.root) from selected_result.value]
  have hv := Stationary.Order124.reference.log_bounds
  rw [show ((2 * 62 : ℕ) : ℝ) = (124 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 124 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 41 39 41 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 124) //
      Word.SameDistances (points Stationary.Order124.root)
        ((points Stationary.Order124.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25789834719342653996 : ℝ) / 10^20 < Real.log (M 124 / (124 : ℝ)^124) ∧
    Real.log (M 124 / (124 : ℝ)^124) < (25789834719342653997 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 124 : ℝ) + 1 / 10^20 = (25789834719342653997 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 124 : ℝ) = (25789834719342653996 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 62 :=
  ⟨Stationary.Order124.reference, selected_result⟩

theorem extend_through (h : Through 61) : Through 62 :=
  Through.next_order (k := 61) h classified

end Erdos1045.Secant.Order124
