module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon90
public import Diameter.FiltersDecisionE
public import Diameter.FiltersReverseE
public import Diameter.BoxSamplesE
public import Diameter.IntervalScoresE
public import Diameter.IntervalPotentialProofE
public import Diameter.IntervalReplay90

/-!
# The optimizer at order 90

Only the estimates for half-order 45 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order90

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 45 :=
  Cone.Selection.of_tables (rs := reps45)
    (single_of_checks (by decide) gridCheck45 accurate45 limit45 (by decide +kernel) treeCheck45)
    filtered45 (by decide +kernel) GridModel.gap45 Box.Cert.pv45
    Potential.ready45 Potential.check45

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 45 ∧ Word.GridRegion 45 :=
  Word.local_of_replay (m := 45) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 45) (by decide) Filters.gridCheck45 (by decide +kernel))
    rectangle_check matrix_check angle_check

theorem selected_result : Word.Description (m := 45) (points Stationary.Order90.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 45) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order90.root) :=
  selected_result.optimal

theorem selected_value :
    M 90 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order90.root i - points Stationary.Order90.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 90 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 90),
      Word.Motion (z ∘ e) (points Stationary.Order90.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 90 : ℝ) < Real.log (M 90 / (90 : ℝ)^90) ∧
    Real.log (M 90 / (90 : ℝ)^90) < (GridTrial.target 90 : ℝ) + 1/10^20 := by
  rw [show M 90 = Δ (points Stationary.Order90.root) from selected_result.value]
  have hv := Stationary.Order90.reference.log_bounds
  rw [show ((2 * 45 : ℕ) : ℝ) = (90 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 90 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 29 29 29 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 90) //
      Word.SameDistances (points Stationary.Order90.root)
        ((points Stationary.Order90.root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25611144371645712864 : ℝ) / 10^20 < Real.log (M 90 / (90 : ℝ)^90) ∧
    Real.log (M 90 / (90 : ℝ)^90) < (25611144371645712865 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 90 : ℝ) + 1 / 10^20 = (25611144371645712865 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 90 : ℝ) = (25611144371645712864 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

/-- The comparison and its equality cases hold for every feasible list of points. -/
theorem global_comparison {z : Fin 90 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points Stationary.Order90.root) ∧
    (Δ z = Δ (points Stationary.Order90.root) ↔
      ∃ e : Equiv.Perm (Fin 90), Word.Motion (z ∘ e) (points Stationary.Order90.root)) := by
  refine ⟨selected_optimal.maximal hz, ?_, ?_⟩
  · exact fun he => (selected_classification z).mp ⟨hz, he.trans selected_optimal.2⟩
  · exact fun h => ((selected_classification z).mpr h).2.trans selected_optimal.2.symm

theorem selected_strict {z : Fin 90 → ℂ} (hz : Feasible z)
    (hn : ∀ e : Equiv.Perm (Fin 90), ¬ Word.Motion (z ∘ e) (points Stationary.Order90.root)) :
    Δ z < Δ (points Stationary.Order90.root) := by
  obtain ⟨hb, he⟩ := global_comparison hz
  exact lt_of_le_of_ne hb (fun h => (he.mp h).elim hn)

theorem classified : Classified 45 :=
  ⟨Stationary.Order90.reference, selected_result⟩

theorem extend_through (h : Through 44) : Through 45 :=
  Through.next_order h classified

end Erdos1045.Secant.Order90
