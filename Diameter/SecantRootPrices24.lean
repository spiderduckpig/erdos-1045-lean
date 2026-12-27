module

public import Diameter.Defs
public import Diameter.SecantFamily24
public import Diameter.SecantComparison
public import Diameter.StationaryAngles24
import Diameter.BuildGroup0405

/-!
# Stationary price tests for order 24
-/

@[expose] public section

namespace Erdos1045.Secant.Order24

open Stationary.Order24 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 240 Stationary.Order24.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 240) (priceK 240) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order24.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 12) root
      (priceL 240) (priceK 240) tau delta 0.02 0.10)) :
    Winner (Word.canonical 12) root (priceL 240) (priceK 240)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order24.canonical.2.1, Stationary.Order24.canonical.1,
    root_prices, Stationary.Order24.rotations, ?_, ?_, by norm_num,
    Stationary.Order24.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order24.edges_eq]
    exact Stationary.Order24.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order24
