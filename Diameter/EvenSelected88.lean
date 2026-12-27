module

public import Diameter.Defs
public import Diameter.SecantWon88
public import Diameter.EvenOrder
public import Diameter.FiltersDecisionE
public import Diameter.FiltersReverseE
public import Diameter.IntervalScoresE
public import Diameter.BoxSamplesE
public import Diameter.IntervalPotentialProofE
public import Diameter.FourierReplay
public import Diameter.ProjectionPSDCheck
public import Diameter.IntervalFast

/-!
# The maximum and all optimizers at order 88

The maximizing polygon is determined by the stationary equations and
the rational isolating ball. Its diameter graph is a cycle with three
pendant edges, whose attachment points have gaps 29, 27 and 29.
-/

@[expose] public section

namespace Erdos1045.Secant.Order88

open Filters Filters.Local Cone.Plain Spectral.Prices
open EvenTrial (OrderChecks)
open Stationary (points)
open Stationary.Order88 (root)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem order_selection : Cone.Selection 44 :=
  Cone.Selection.of_tables (rs := reps44)
    (single_of_checks (by decide) gridCheck44 accurate44 limit44 (by decide +kernel) treeCheck44)
    filtered44 (by decide +kernel) GridModel.gap44 Box.Cert.pv44
    Potential.ready44 Potential.check44

private theorem scalarCheck : replay 88 = true := by decide +kernel

private theorem matrixCheck : PSD.check 88 = true := by decide +kernel

private theorem angleCheck : GridAngle.Ticks.Verified 88 := by decide +kernel

theorem order_checks : OrderChecks 44 where
  lower := by decide
  upper := by decide
  selection := order_selection
  cap := score_cap_grid (m := 44) (by decide) gridCheck44 (by decide +kernel)
  scalar := scalarCheck
  matrix := matrixCheck
  angles := angleCheck

theorem selected_wins : Replay.Wins Stationary.Order88.reference :=
  ⟨Secant.Order88.priceL 536838144, Secant.Order88.priceK 536838144, Secant.Order88.root_winner⟩

theorem selected_accepted :
    Replay.Accepted (Stationary.Proposal.choose 44 (by decide) (by decide)) :=
  ⟨Stationary.Order88.reference, rfl, selected_wins⟩

theorem classified : Classified 44 :=
  order_checks.classified selected_accepted

theorem extend_through (h : Through 43) : Through 44 :=
  Through.next_order (k := 43) h classified

theorem selected_result : Word.Description (m := 44) (points root) :=
  order_checks.description selected_wins

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 88 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Secant.Δ_eq_prod _)

theorem selected_classification (z : Fin 88 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 88), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_sharp {z : Fin 88 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points root) ∧
    (Δ z = Δ (points root) ↔ ∃ e : Equiv.Perm (Fin 88), Word.Motion (z ∘ e) (points root)) :=
  order_checks.sharp selected_wins hz

theorem selected_diameter_graph {z : Fin 88 → ℂ} (hz : Optimal z) :
    Word.ThreeLeaf z 29 27 29 :=
  selected_result.graph_of_optimal hz

theorem selected_recover {y : Stationary.State 88}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode Stationary.Order88.center) Stationary.radius)
    (hs : Stationary.kkt (Word.endpoints (Word.canonical 44)) (regular 88) y = 0) :
    Word.Description (m := 44) (points y) :=
  order_checks.recover selected_wins hy hs

theorem selected_bounds :
    (GridTrial.target 88 : ℝ) < Real.log (M 88 / (88 : ℝ)^88) ∧
    Real.log (M 88 / (88 : ℝ)^88) < (GridTrial.target 88 : ℝ) + 1/10^20 :=
  order_checks.log_bounds selected_wins

theorem selected_digits :
    ⌊Real.log (M 88 / (88 : ℝ)^88) * 10^20⌋₊ = 25542428204187318170 :=
  order_checks.log_digits selected_wins

end Erdos1045.Secant.Order88
