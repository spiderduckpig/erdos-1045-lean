module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon100
public import Diameter.FiltersDecisionF
public import Diameter.FiltersReverseF
public import Diameter.BoxSamplesF
public import Diameter.IntervalScoresF
public import Diameter.IntervalPotentialProofF
public import Diameter.FourierReplay92
public import Diameter.IntervalProofG
public import Diameter.ProjectionPSDRowsF

/-!
# The optimizer at order 100

Only the estimates for half-order 50 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order100

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 50 :=
  Cone.Selection.of_tables (rs := reps50)
    (single_of_checks (by decide) gridCheck50 accurate50 limit50 (by decide +kernel) treeCheck50)
    filtered50 (by decide +kernel) GridModel.gap50 Box.Cert.pv50
    Potential.ready50 Potential.check50

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 50 ∧ Word.GridRegion 50 :=
  Word.local_of_replay (m := 50) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 50) (by decide) Filters.gridCheck50 (by decide +kernel))
    Spectral.Prices.replay100 Cone.Plain.PSD.check100 GridAngle.Ticks.middle100

theorem selected_result : Word.Description (m := 50) (points Stationary.Order100.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 50) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order100.root) :=
  selected_result.optimal

theorem selected_value :
    M 100 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order100.root i - points Stationary.Order100.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 100 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 100),
      Word.Motion (z ∘ e) (points Stationary.Order100.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 100 : ℝ) < Real.log (M 100 / (100 : ℝ)^100) ∧
    Real.log (M 100 / (100 : ℝ)^100) < (GridTrial.target 100 : ℝ) + 1/10^20 := by
  rw [show M 100 = Δ (points Stationary.Order100.root) from selected_result.value]
  have hv := Stationary.Order100.reference.log_bounds
  rw [show ((2 * 50 : ℕ) : ℝ) = (100 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 100 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 33 31 33 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 100) //
      Word.SameDistances (points Stationary.Order100.root)
        ((points Stationary.Order100.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25640703071498576057 : ℝ) / 10^20 < Real.log (M 100 / (100 : ℝ)^100) ∧
    Real.log (M 100 / (100 : ℝ)^100) < (25640703071498576058 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 100 : ℝ) + 1 / 10^20 = (25640703071498576058 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 100 : ℝ) = (25640703071498576057 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 50 :=
  ⟨Stationary.Order100.reference, selected_result⟩

theorem extend_through (h : Through 49) : Through 50 :=
  Through.next_order h classified

end Erdos1045.Secant.Order100
