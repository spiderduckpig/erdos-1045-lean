module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.MatrixSelected106
public import Diameter.FiltersDecisionG
public import Diameter.FiltersReverseG
public import Diameter.BoxSamplesG
public import Diameter.IntervalScoresG
public import Diameter.IntervalPotentialProofG
public import Diameter.FourierReplay102
public import Diameter.IntervalProofH
public import Diameter.ProjectionPSDRowsF

/-!
# The optimizer at order 106

Use the score, localization and selection bounds at half-order 53.
Within the selected orbit the comparison is at the isolated stationary
solution in its fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order106

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 53 :=
  Cone.Selection.of_tables (rs := reps53)
    (single_of_checks (by decide) gridCheck53 accurate53 limit53 (by decide +kernel) treeCheck53)
    filtered53 (by decide +kernel) GridModel.gap53 Box.Cert.pv53
    Potential.ready53 Potential.check53

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 53 ∧ Word.GridRegion 53 :=
  Word.local_of_replay (m := 53) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 53) (by decide) Filters.gridCheck53 (by decide +kernel))
    Spectral.Prices.replay106 Cone.Plain.PSD.check106 GridAngle.Ticks.middle106

theorem selected_result : Word.Description (m := 53) (points Stationary.Order106.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 53) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order106.root) :=
  selected_result.optimal

theorem selected_value :
    M 106 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order106.root i - points Stationary.Order106.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 106 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 106),
      Word.Motion (z ∘ e) (points Stationary.Order106.root) :=
  selected_result.unique z

/-- The original diameter constraint suffices. Equality determines the
configuration up to a permutation and a Euclidean isometry. -/
theorem ordered_bound (z : Fin 106 → ℂ) (hz : ∀ i j, ‖z i - z j‖ ≤ 2) :
    Δ z ≤ Δ (points Stationary.Order106.root) ∧
    (Δ z = Δ (points Stationary.Order106.root) ↔
      ∃ e : Equiv.Perm (Fin 106), Word.Motion (z ∘ e) (points Stationary.Order106.root)) := by
  rw [← selected_result.value]
  exact ⟨Δ_le_M hz, fun he => (selected_classification z).mp ⟨hz, he⟩,
    fun hm => ((selected_classification z).mpr hm).2⟩

theorem selected_bounds :
    (GridTrial.target 106 : ℝ) < Real.log (M 106 / (106 : ℝ)^106) ∧
    Real.log (M 106 / (106 : ℝ)^106) < (GridTrial.target 106 : ℝ) + 1/10^20 := by
  rw [show M 106 = Δ (points Stationary.Order106.root) from selected_result.value]
  have hv := Stationary.Order106.reference.log_bounds
  rw [show ((2 * 53 : ℕ) : ℝ) = (106 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 106 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 35 33 35 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 106) //
      Word.SameDistances (points Stationary.Order106.root)
        ((points Stationary.Order106.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25683096667437785844 : ℝ) / 10^20 < Real.log (M 106 / (106 : ℝ)^106) ∧
    Real.log (M 106 / (106 : ℝ)^106) < (25683096667437785845 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 106 : ℝ) + 1 / 10^20 = (25683096667437785845 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 106 : ℝ) = (25683096667437785844 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 53 :=
  ⟨Stationary.Order106.reference, selected_result⟩

theorem extend_through (h : Through 52) : Through 53 :=
  Through.next_order h classified

end Erdos1045.Secant.Order106

