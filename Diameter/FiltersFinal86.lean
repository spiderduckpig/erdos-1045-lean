module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon86
public import Diameter.FiltersDecisionE
public import Diameter.FiltersReverseE
public import Diameter.BoxSamplesE
public import Diameter.IntervalScoresE
public import Diameter.IntervalPotentialProofE
public import Diameter.FiltersReplay86

/-!
# The global comparison at order 86

The finite sign test bounds the best score on the regular grid. This
gives the localization budgets. Applying the same test inside the
resulting region selects a single orbit. The stationary comparison
then decides equality on that orbit.
-/

@[expose] public section

namespace Erdos1045.Secant.Order86

open Stationary (points)
open Stationary.Order86 (root)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 43 :=
  Cone.Selection.of_tables (rs := reps43)
    (single_of_checks (by decide) gridCheck43 accurate43 limit43 (by decide +kernel) treeCheck43)
    filtered43 (by decide +kernel) GridModel.gap43 Box.Cert.pv43
    Potential.ready43 Potential.check43

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 43 ∧ Word.GridRegion 43 :=
  Word.local_of_replay (m := 43) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 43) (by decide) Filters.gridCheck43 (by decide +kernel))
    rectangle_check matrix_check angle_check

theorem selected_result : Word.Description (m := 43) (points root) := by
  obtain ⟨h, hr⟩ := localization
  exact Word.description_secant (m := 43) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 86 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 86 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 86), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_comparison {z : Fin 86 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points root) ∧
      (Δ z = Δ (points root) ↔ ∃ e : Equiv.Perm (Fin 86), Word.Motion (z ∘ e) (points root)) := by
  refine ⟨(Δ_le_M hz).trans_eq selected_result.value, ?_⟩
  exact ⟨fun he => (selected_classification z).mp ⟨hz, he.trans selected_result.value.symm⟩,
    fun he => ((selected_classification z).mpr he).2.trans selected_result.value⟩

theorem selected_bounds :
    (GridTrial.target 86 : ℝ) < Real.log (M 86 / (86:ℝ)^86) ∧
    Real.log (M 86 / (86:ℝ)^86) < (GridTrial.target 86 : ℝ) + 1/10^20 := by
  rw [show M 86 = Δ (points root) from selected_result.value]
  have h := Stationary.Order86.reference.log_bounds
  rw [show ((2 * 43 : ℕ) : ℝ) = (86 : ℝ) by norm_num] at h
  exact h

theorem selected_decimal :
    0.25525219468462279414 < Real.log (M 86 / (86:ℝ)^86) ∧
    Real.log (M 86 / (86:ℝ)^86) < 0.25525219468462279415 := by
  have h := selected_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

theorem optimal_graph {z : Fin 86 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 27 29 27 :=
  selected_result.graph_of_optimal h

theorem selected_reflection : Word.Reflection (m := 43) (points root) :=
  selected_result.reflection

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 86) // Word.SameDistances (points root) (points root ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem classified : Classified 43 :=
  ⟨Stationary.Order86.reference, selected_result⟩

theorem extend_through (h : Through 42) : Through 43 :=
  Through.next_order h classified

end Erdos1045.Secant.Order86
