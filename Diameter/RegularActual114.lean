module

public import Diameter.Defs
public import Diameter.WordIsometry
public import Diameter.ConeSelection
public import Diameter.RegularMediumGrid
public import Diameter.SecantDispatchBase
public import Diameter.SecantWon114
public import Diameter.FiltersDecisionH
public import Diameter.FiltersReverseH
public import Diameter.BoxSamplesH
public import Diameter.IntervalScoresH
public import Diameter.IntervalPotentialProofH
public import Diameter.RegularReplay114
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The maximum and equality cases for 114 sites

Only the estimates for half-order 57 are used in the two reductions.
The word selection supplies a score cap to the localization argument.
The resulting region bounds allow the same selection to certify the
balanced orbit, where the comparison uses the isolated stationary root.
-/

@[expose] public section

namespace Erdos1045.Secant.Order114

open Stationary (points)

open Filters Filters.Local in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem selection : Cone.Selection 57 :=
  Cone.Selection.of_tables (rs := reps57)
    (single_of_checks (by decide) gridCheck57 accurate57 limit57 (by decide +kernel) treeCheck57)
    filtered57 (by decide +kernel) GridModel.gap57 Box.Cert.pv57
    Potential.ready57 Potential.check57

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem localization : Word.Localizes 57 ∧ Word.GridRegion 57 :=
  Word.local_of_replay (m := 57) (by decide) (by decide)
    (fun _ hs => Cone.best_of_single selection.one hs)
    (Cone.Plain.score_cap_grid (m := 57) (by decide) Filters.gridCheck57 (by decide +kernel))
    replay_checked psd_checked angles_checked

theorem selected_result : Word.Description (m := 57) (points Stationary.Order114.root) := by
  obtain ⟨h,hr⟩ := localization
  exact Word.description_secant (m := 57) (by decide) (h.noLong (by decide) (by decide))
    (selection.selects (by decide) (by decide) hr) hr root_winner

theorem selected_optimal : Optimal (points Stationary.Order114.root) :=
  selected_result.optimal

theorem selected_value :
    M 114 = ∏ i, ∏ j ∈ Finset.Iio i,
      ‖points Stationary.Order114.root i - points Stationary.Order114.root j‖ ^ 2 :=
  selected_result.value.trans (Δ_eq_prod _)

theorem selected_classification (z : Fin 114 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 114),
      Word.Motion (z ∘ e) (points Stationary.Order114.root) :=
  selected_result.unique z

theorem global_comparison {z : Fin 114 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points Stationary.Order114.root) ∧
    (Δ z = Δ (points Stationary.Order114.root) ↔
      ∃ e : Equiv.Perm (Fin 114), Word.Motion (z ∘ e) (points Stationary.Order114.root)) := by
  rw [← selected_result.value]
  exact ⟨Δ_le_M hz, fun he => (selected_classification z).mp ⟨hz, he⟩,
    fun hm => ((selected_classification z).mpr hm).2⟩

theorem selected_strict {z : Fin 114 → ℂ} (hz : Feasible z)
    (hn : ∀ e : Equiv.Perm (Fin 114), ¬ Word.Motion (z ∘ e) (points Stationary.Order114.root)) :
    Δ z < Δ (points Stationary.Order114.root) := by
  obtain ⟨hb, he⟩ := global_comparison hz
  exact lt_of_le_of_ne hb (fun h => (he.mp h).elim hn)

theorem of_solution {y : Stationary.State 114}
    (hb : y ∈ Metric.closedBall (Stationary.Grid.decode Stationary.Order114.center) (1/10^23))
    (he : Stationary.kkt (Word.endpoints (Word.canonical 57)) (regular 114) y = 0) :
    Word.Description (m := 57) (points y) := by
  rw [Stationary.Order114.reference.unique y hb he]
  exact selected_result

theorem selected_bounds :
    (GridTrial.target 114 : ℝ) < Real.log (M 114 / (114 : ℝ)^114) ∧
    Real.log (M 114 / (114 : ℝ)^114) < (GridTrial.target 114 : ℝ) + 1/10^20 := by
  rw [show M 114 = Δ (points Stationary.Order114.root) from selected_result.value]
  have hv := Stationary.Order114.reference.log_bounds
  rw [show ((2 * 57 : ℕ) : ℝ) = (114 : ℝ) by norm_num] at hv
  exact hv

theorem optimal_graph {z : Fin 114 → ℂ} (h : Optimal z) : Word.ThreeLeaf z 37 37 37 :=
  selected_result.graph_of_optimal h

theorem selected_symmetry_count :
    Nat.card {p : Equiv.Perm (Fin 114) //
      Word.SameDistances (points Stationary.Order114.root)
        ((points Stationary.Order114.root) ∘ p)} = 6 :=
  (selected_result.symmetry_count (by decide)).trans (by decide)

theorem selected_numeric_bounds :
    (25765839651275634526 : ℝ) / 10^20 < Real.log (M 114 / (114 : ℝ)^114) ∧
    Real.log (M 114 / (114 : ℝ)^114) < (25765839651275634527 : ℝ) / 10^20 := by
  have hu : (GridTrial.target 114 : ℝ) + 1 / 10^20 = (25765839651275634527 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  have hl : (GridTrial.target 114 : ℝ) = (25765839651275634526 : ℝ) / 10^20 := by
    norm_num [GridTrial.target, GridTrial.targetNum]
  rw [← hl, ← hu]
  exact selected_bounds

theorem selected_digits :
    ⌊Real.log (M 114 / (114 : ℝ)^114) * 10^20⌋₊ = 25765839651275634526 := by
  obtain ⟨ha, hb⟩ := selected_bounds
  simp only [GridTrial.target, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at ha hb
  rw [← add_div] at hb
  have hp : 0 < (10:ℝ)^20 := by positivity
  have hlo := (div_lt_iff₀ hp).mp ha
  refine Eq.trans (b := GridTrial.targetNum 114) ?_ (by decide +kernel)
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo.le)).mpr
    ⟨hlo.le, (lt_div_iff₀ hp).mp hb⟩

theorem classified : Classified 57 :=
  ⟨Stationary.Order114.reference, selected_result⟩

theorem extend_through (h : Through 56) : Through 57 :=
  Through.next_order (k := 56) h classified

end Erdos1045.Secant.Order114
