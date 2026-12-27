module

public import Diameter.Defs
public import Diameter.SecantWon66
public import Diameter.EvenOrder
public import Diameter.FiltersDecisionC
public import Diameter.FiltersReverseC
public import Diameter.IntervalScoresC
public import Diameter.BoxSamplesC
public import Diameter.IntervalPotentialProofC
public import Diameter.FourierReplay58
public import Diameter.ProjectionPSDRowsC
public import Diameter.IntervalProofD

/-!
# The maximum and all optimizers at order 66

The maximizing polygon is determined by the stationary equations and
the rational isolating ball. Its diameter graph is a cycle with three
pendant edges, whose attachment points have gaps 21, 21 and 21.
-/

@[expose] public section

namespace Erdos1045.Secant.Order66

open Filters Filters.Local Cone.Plain Spectral.Prices
open EvenTrial (OrderChecks)
open Stationary (points)
open Stationary.Order66 (root)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem order_selection : Cone.Selection 33 :=
  Cone.Selection.of_tables (rs := reps33)
    (single_of_checks (by decide) gridCheck33 accurate33 limit33 (by decide +kernel) treeCheck33)
    filtered33 (by decide +kernel) GridModel.gap33 Box.Cert.pv33
    Potential.ready33 Potential.check33

theorem order_checks : OrderChecks 33 where
  lower := by decide
  upper := by decide
  selection := order_selection
  cap := score_cap_grid (m := 33) (by decide) gridCheck33 (by decide +kernel)
  scalar := replay66
  matrix := PSD.check66
  angles := GridAngle.Ticks.middle66

theorem selected_wins : Replay.Wins Stationary.Order66.reference :=
  ⟨Secant.Order66.priceL 4192256, Secant.Order66.priceK 4192256, Secant.Order66.root_winner⟩

theorem selected_accepted :
    Replay.Accepted (Stationary.Proposal.choose 33 (by decide) (by decide)) :=
  ⟨Stationary.Order66.reference, rfl, selected_wins⟩

theorem classified : Classified 33 :=
  order_checks.classified selected_accepted

theorem extend_through (h : Through 32) : Through 33 :=
  Through.next_order (k := 32) h classified

theorem selected_result : Word.Description (m := 33) (points root) :=
  order_checks.description selected_wins

theorem selected_optimal : Optimal (points root) := selected_result.optimal

theorem selected_value :
    M 66 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  selected_result.value.trans (Secant.Δ_eq_prod _)

theorem selected_classification (z : Fin 66 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 66), Word.Motion (z ∘ e) (points root) :=
  selected_result.unique z

theorem selected_sharp {z : Fin 66 → ℂ} (hz : Feasible z) :
    Δ z ≤ Δ (points root) ∧
    (Δ z = Δ (points root) ↔ ∃ e : Equiv.Perm (Fin 66), Word.Motion (z ∘ e) (points root)) :=
  order_checks.sharp selected_wins hz

theorem selected_diameter_graph {z : Fin 66 → ℂ} (hz : Optimal z) :
    Word.ThreeLeaf z 21 21 21 :=
  selected_result.graph_of_optimal hz

theorem selected_rotation : Word.ThirdTurn (m := 33) (points root) :=
  selected_result.rotation (by decide)

theorem selected_recover {y : Stationary.State 66}
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode Stationary.Order66.center) Stationary.radius)
    (hs : Stationary.kkt (Word.endpoints (Word.canonical 33)) (regular 66) y = 0) :
    Word.Description (m := 33) (points y) :=
  order_checks.recover selected_wins hy hs

theorem selected_bounds :
    (GridTrial.target 66 : ℝ) < Real.log (M 66 / (66 : ℝ)^66) ∧
    Real.log (M 66 / (66 : ℝ)^66) < (GridTrial.target 66 : ℝ) + 1/10^20 :=
  order_checks.log_bounds selected_wins

theorem selected_digits :
    ⌊Real.log (M 66 / (66 : ℝ)^66) * 10^20⌋₊ = 25388734985792557568 :=
  order_checks.log_digits selected_wins

end Erdos1045.Secant.Order66
