module

public import Diameter.Defs
public import Diameter.SecantWon110
public import Diameter.EvenOrder
public import Diameter.FiltersDecisionG
public import Diameter.FiltersReverseG
public import Diameter.IntervalScoresG
public import Diameter.BoxSamplesG
public import Diameter.IntervalPotentialProofG
public import Diameter.FourierReplay
public import Diameter.ProjectionPSDCheck
public import Diameter.IntervalFast

/-!
# The maximum and all optimizers at order 110

The maximizing polygon is determined by the stationary equations and
the rational isolating ball. Its diameter graph is a cycle with three
pendant edges, whose attachment points have gaps 35, 37 and 35.
-/

@[expose] public section

namespace Erdos1045.Secant.Order110

open Filters Filters.Local Cone.Plain Spectral.Prices
open EvenTrial (OrderChecks)
open Stationary (points)
open Stationary.Order110 (root)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem order_selection : Cone.Selection 55 :=
  Cone.Selection.of_tables (rs := reps55)
    (single_of_checks (by decide) gridCheck55 accurate55 limit55 (by decide +kernel) treeCheck55)
    filtered55 (by decide +kernel) GridModel.gap55 Box.Cert.pv55
    Potential.ready55 Potential.check55

private theorem scalarCheck : replay 110 = true := by decide +kernel

private theorem matrixCheck : PSD.check 110 = true := by decide +kernel

private theorem angleCheck : GridAngle.Ticks.Verified 110 := by decide +kernel

theorem order_checks : OrderChecks 55 where
  lower := by decide
  upper := by decide
  selection := order_selection
  cap := score_cap_grid (m := 55) (by decide) gridCheck55 (by decide +kernel)
  scalar := scalarCheck
  matrix := matrixCheck
  angles := angleCheck

theorem selected_wins : Replay.Wins Stationary.Order110.reference :=
  ⟨Secant.Order110.priceL 68719214592, Secant.Order110.priceK 68719214592, Secant.Order110.root_winner⟩

theorem selected_accepted :
    Replay.Accepted (Stationary.Proposal.choose 55 (by decide) (by decide)) :=
  ⟨Stationary.Order110.reference, rfl, selected_wins⟩

theorem classified : Classified 55 :=
  order_checks.classified selected_accepted

theorem extend_through (h : Through 54) : Through 55 :=
  Through.next_order (k := 54) h classified

theorem selected_result : Word.Description (m := 55) (points root) :=
  order_checks.description selected_wins

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 110 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Secant.Δ_eq_prod _)

theorem selected_classification (z : Fin 110 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 110), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_sharp {z : Fin 110 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points root) ∧
    (Δ z = Δ (points root) ↔ ∃ e : Equiv.Perm (Fin 110), Word.Motion (z ∘ e) (points root)) :=
  order_checks.sharp selected_wins hz

theorem selected_diameter_graph {z : Fin 110 → ℂ} (hz : Optimal z) :
    Word.ThreeLeaf z 35 37 35 :=
  selected_result.graph_of_optimal hz

theorem selected_recover {y : Stationary.State 110}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode Stationary.Order110.center) Stationary.radius)
    (hs : Stationary.kkt (Word.endpoints (Word.canonical 55)) (regular 110) y = 0) :
    Word.Description (m := 55) (points y) :=
  order_checks.recover selected_wins hy hs

theorem selected_bounds :
    (GridTrial.target 110 : ℝ) < Real.log (M 110 / (110 : ℝ)^110) ∧
    Real.log (M 110 / (110 : ℝ)^110) < (GridTrial.target 110 : ℝ) + 1/10^20 :=
  order_checks.log_bounds selected_wins

theorem selected_digits :
    ⌊Real.log (M 110 / (110 : ℝ)^110) * 10^20⌋₊ = 25709866180581023999 :=
  order_checks.log_digits selected_wins

end Erdos1045.Secant.Order110
