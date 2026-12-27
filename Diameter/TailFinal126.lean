module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon126
public import Diameter.FiltersDecisionI
public import Diameter.FiltersReverseI
public import Diameter.BoxSamplesI
public import Diameter.IntervalScoresI
public import Diameter.IntervalPotentialProofI
public import Diameter.FourierReplay126
public import Diameter.IntervalProofZ
public import Diameter.ProjectionPSDRowsI

/-!
# The optimizer at order 126

Only the estimates for half-order 63 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order126

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 63 :=
  Cone.Selection.of_tables (rs := reps63)
    (single_of_checks (by decide) gridCheck63 accurate63 limit63 (by decide +kernel) treeCheck63)
    filtered63 (by decide +kernel) GridModel.gap63 Box.Cert.pv63
    Potential.ready63 Potential.check63

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 63 ∧ Word.GridRegion 63 :=
  Word.local_of_replay (m := 63) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 63) (by decide) Filters.gridCheck63 (by decide +kernel))
    Spectral.Prices.replay126 Cone.Plain.PSD.check126 GridAngle.Ticks.middle126

theorem selected_result : Word.Description (m := 63) (points Stationary.Order126.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 63) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order126.root) :=
  selected_result.optimal

theorem selected_value :
    M 126 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order126.root i - points Stationary.Order126.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 126 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 126),
      Word.Motion (z ∘ e) (points Stationary.Order126.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 126 : ℝ) < Real.log (M 126 / (126 : ℝ)^126) ∧
    Real.log (M 126 / (126 : ℝ)^126) < (GridTrial.target 126 : ℝ) + 1/10^20 := by
  rw [show M 126 = Δ (points Stationary.Order126.root) from selected_result.value]
  have hv := Stationary.Order126.reference.log_bounds
  rw [show ((2 * 63 : ℕ) : ℝ) = (126 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 126 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 41 41 41 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 126) //
      Word.SameDistances (points Stationary.Order126.root)
        ((points Stationary.Order126.root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25826290528962043542 : ℝ) / 10^20 < Real.log (M 126 / (126 : ℝ)^126) ∧
    Real.log (M 126 / (126 : ℝ)^126) < (25826290528962043543 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 126 : ℝ) + 1 / 10^20 = (25826290528962043543 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 126 : ℝ) = (25826290528962043542 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 63 :=
  ⟨Stationary.Order126.reference, selected_result⟩

theorem extend_through (h : Through 62) : Through 63 :=
  Through.next_order (k := 62) h classified

end Erdos1045.Secant.Order126
