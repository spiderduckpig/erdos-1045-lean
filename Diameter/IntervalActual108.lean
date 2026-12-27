module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon108
public import Diameter.FiltersDecisionG
public import Diameter.FiltersReverseG
public import Diameter.BoxSamplesG
public import Diameter.IntervalScoresG
public import Diameter.IntervalPotentialProofG
public import Diameter.IntervalReplay108

/-!
# The optimizer at order 108

Only the estimates for half-order 54 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order108

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 54 :=
  Cone.Selection.of_tables (rs := reps54)
    (single_of_checks (by decide) gridCheck54 accurate54 limit54 (by decide +kernel) treeCheck54)
    filtered54 (by decide +kernel) GridModel.gap54 Box.Cert.pv54
    Potential.ready54 Potential.check54

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 54 ∧ Word.GridRegion 54 :=
  Word.local_of_replay (m := 54) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 54) (by decide) Filters.gridCheck54 (by decide +kernel))
    rectangle_check matrix_check angle_check

theorem selected_result : Word.Description (m := 54) (points Stationary.Order108.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 54) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order108.root) :=
  selected_result.optimal

theorem selected_value :
    M 108 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order108.root i - points Stationary.Order108.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 108 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 108),
      Word.Motion (z ∘ e) (points Stationary.Order108.root) :=
  selected_result.unique z

theorem selected_bounds :
    (GridTrial.target 108 : ℝ) < Real.log (M 108 / (108 : ℝ)^108) ∧
    Real.log (M 108 / (108 : ℝ)^108) < (GridTrial.target 108 : ℝ) + 1/10^20 := by
  rw [show M 108 = Δ (points Stationary.Order108.root) from selected_result.value]
  have hv := Stationary.Order108.reference.log_bounds
  rw [show ((2 * 54 : ℕ) : ℝ) = (108 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 108 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 35 35 35 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 108) //
      Word.SameDistances (points Stationary.Order108.root)
        ((points Stationary.Order108.root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25731883779530197780 : ℝ) / 10^20 < Real.log (M 108 / (108 : ℝ)^108) ∧
    Real.log (M 108 / (108 : ℝ)^108) < (25731883779530197781 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 108 : ℝ) + 1 / 10^20 = (25731883779530197781 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 108 : ℝ) = (25731883779530197780 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

/-- The comparison and its equality cases hold for every feasible list of points. -/
theorem global_comparison {z : Fin 108 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points Stationary.Order108.root) ∧
    (Δ z = Δ (points Stationary.Order108.root) ↔
      ∃ e : Equiv.Perm (Fin 108), Word.Motion (z ∘ e) (points Stationary.Order108.root)) := by
  refine ⟨selected_optimal.maximal hz, ?_, ?_⟩
  · exact fun he => (selected_classification z).mp ⟨hz, he.trans selected_optimal.2⟩
  · exact fun h => ((selected_classification z).mpr h).2.trans selected_optimal.2.symm

theorem selected_strict {z : Fin 108 → ℂ} (hz : Feasible z)
    (hn : ∀ e : Equiv.Perm (Fin 108), ¬ Word.Motion (z ∘ e) (points Stationary.Order108.root)) :
    Δ z < Δ (points Stationary.Order108.root) := by
  obtain ⟨hb, he⟩ := global_comparison hz
  exact lt_of_le_of_ne hb (fun h => (he.mp h).elim hn)

theorem classified : Classified 54 :=
  ⟨Stationary.Order108.reference, selected_result⟩

theorem extend_through (h : Through 53) : Through 54 :=
  Through.next_order h classified

end Erdos1045.Secant.Order108
