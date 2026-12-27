module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon94
public import Diameter.FiltersDecisionF
public import Diameter.FiltersReverseF
public import Diameter.BoxSamplesF
public import Diameter.IntervalScoresF
public import Diameter.IntervalPotentialProofF
public import Diameter.FourierReplay
public import Diameter.IntervalFast
public import Diameter.ProjectionPSDCheck

/-!
# The optimizer at order 94

The checked sign table bounds the score of any optimizer. The cone and
angle inequalities then place it in the region covered by the comparison
with the stationary root. The three leaves of the diameter graph attach to
the cycle at gaps of 31, 29 and 31 edges.
-/

@[expose] public section

namespace Erdos1045.Secant.Order94

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 47 :=
  Cone.Selection.of_tables (rs := reps47)
    (single_of_checks (by decide) gridCheck47 accurate47 limit47 (by decide +kernel) treeCheck47)
    filtered47 (by decide +kernel) GridModel.gap47 Box.Cert.pv47
    Potential.ready47 Potential.check47

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 47 ∧ Word.GridRegion 47 :=
  Word.local_of_replay (m := 47) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 47) (by decide) Filters.gridCheck47 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem selected_result : Word.Description (m := 47) (points Stationary.Order94.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 47) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order94.root) :=
  selected_result.optimal

theorem selected_value :
    M 94 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order94.root i - points Stationary.Order94.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 94 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 94),
      Word.Motion (z ∘ e) (points Stationary.Order94.root) :=
  selected_result.unique z

/-- The ordered distance product attains its sharp bound exactly on the
isometry and relabelling orbit of the selected root. -/
theorem selected_ordered_product {z : Fin 94 → ℂ} (hf : ∀ i j, ‖z i - z j‖ ≤ 2) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) ≤ M 94 ∧
      ((∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) = M 94 ↔
        ∃ e : Equiv.Perm (Fin 94), Word.Motion (z ∘ e) (points Stationary.Order94.root)) := by
  refine ⟨Δ_le_M (z := z) hf, ?_⟩
  rw [← selected_classification]
  exact ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩

theorem selected_strict {z : Fin 94 → ℂ} (hf : Feasible z)
    (hne : ∀ e : Equiv.Perm (Fin 94), ¬ Word.Motion (z ∘ e) (points Stationary.Order94.root)) :
    Δ z < Δ (points Stationary.Order94.root) := by
  rw [← selected_result.value]
  refine lt_of_le_of_ne (Δ_le_M hf) fun he => ?_
  obtain ⟨e,h⟩ := (selected_classification z).mp ⟨hf,he⟩
  exact hne e h

theorem selected_bounds :
    (GridTrial.target 94 : ℝ) < Real.log (M 94 / (94 : ℝ)^94) ∧
    Real.log (M 94 / (94 : ℝ)^94) < (GridTrial.target 94 : ℝ) + 1/10^20 := by
  rw [show M 94 = Δ (points Stationary.Order94.root) from selected_result.value]
  have hv := Stationary.Order94.reference.log_bounds
  rw [show ((2 * 47 : ℕ) : ℝ) = (94 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 94 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 31 29 31 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 94) //
      Word.SameDistances (points Stationary.Order94.root)
        ((points Stationary.Order94.root) ∘ p)} = 2 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25594041001139176589 : ℝ) / 10^20 < Real.log (M 94 / (94 : ℝ)^94) ∧
    Real.log (M 94 / (94 : ℝ)^94) < (25594041001139176590 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 94 : ℝ) + 1 / 10^20 = (25594041001139176590 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 94 : ℝ) = (25594041001139176589 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem classified : Classified 47 :=
  ⟨Stationary.Order94.reference, selected_result⟩

theorem extend_through (h : Through 46) : Through 47 :=
  Through.next_order h classified

end Erdos1045.Secant.Order94
