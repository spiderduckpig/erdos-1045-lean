module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.FrozenLocal92
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon92
public import Diameter.FiltersDecisionF
public import Diameter.FiltersFast
public import Diameter.BoxSamplesF
public import Diameter.IntervalScore
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected

/-!
# Global optimality at order 92

First use the sign certificate to bound the grid score of a possible
maximizer. After localization the same certificate selects the balanced
orbit. The stationary comparison on this orbit gives the equality case.
-/

@[expose] public section

namespace Erdos1045.Secant.Order92

open Stationary (points)
open Stationary.Order92 (root)

open Filters in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem reverse_check : reverseCheck 46 reps46 prices46 1422217 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem selection : Cone.Selection 46 :=
  Cone.Selection.of_tables (rs := reps46)
    (single_of_checks (by decide) gridCheck46 accurate46 limit46 (by decide +kernel) treeCheck46)
    (fun hi x hx hL => reverseCheck_sound accurate46 limit46 reverse_check hi x hx hL)
    (by decide +kernel)
    (GridModel.gap_of_check (by decide) gridCheck46 (by decide +kernel))
    Box.Cert.pv46 ⟨grid46, by decide +kernel, gridCheck46⟩ (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 46 ∧ Word.GridRegion 46 :=
  Word.local_of_node_replay (m := 46) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 46) (by decide) Filters.gridCheck46 (by decide +kernel))
    replay_scalar replay_matrix replay_angles replay_nodes

theorem selected_result : Word.Description (m := 46) (points root) := by
  obtain ⟨h, hr⟩ := localization
  exact Word.description_secant (m := 46) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 92 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 92 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 92), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_comparison {z : Fin 92 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points root) ∧
      (Δ z = Δ (points root) ↔ ∃ e : Equiv.Perm (Fin 92), Word.Motion (z ∘ e) (points root)) := by
  refine ⟨(Δ_le_M hz).trans_eq selected_result.value, ?_⟩
  exact ⟨fun he => (selected_classification z).mp ⟨hz, he.trans selected_result.value.symm⟩,
    fun he => ((selected_classification z).mpr he).2.trans selected_result.value⟩

theorem selected_bounds :
    (GridTrial.target 92 : ℝ) < Real.log (M 92 / (92:ℝ)^92) ∧
    Real.log (M 92 / (92:ℝ)^92) < (GridTrial.target 92 : ℝ) + 1/10^20 := by
  rw [show M 92 = Δ (points root) from selected_result.value]
  have h := Stationary.Order92.reference.log_bounds
  rw [show ((2 * 46 : ℕ) : ℝ) = (92 : ℝ) by norm_num] at h
  exact h

theorem selected_decimal :
    0.25578436662269014665 < Real.log (M 92 / (92:ℝ)^92) ∧
    Real.log (M 92 / (92:ℝ)^92) < 0.25578436662269014666 := by
  have h := selected_bounds
  norm_num [GridTrial.target, GridTrial.targetNum] at h ⊢
  exact h

theorem optimal_graph {z : Fin 92 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 29 31 29 :=
  selected_result.graph_of_optimal h

theorem selected_reflection : Word.Reflection (m := 46) (points root) :=
  selected_result.reflection

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 92) // Word.SameDistances (points root) (points root ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem classified : Classified 46 :=
  ⟨Stationary.Order92.reference, selected_result⟩

theorem extend_through (h : Through 45) : Through 46 :=
  Through.next_order h classified

end Erdos1045.Secant.Order92
