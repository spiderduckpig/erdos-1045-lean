module

public import Diameter.Defs
public import Diameter.SecantFamily42
public import Diameter.SecantComparison
public import Diameter.StationaryAngles42
import Diameter.BuildGroup0401

/-!
# Stationary price tests for order 42
-/

@[expose] public section

namespace Erdos1045.Secant.Order42

open Stationary.Order42 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 16256 Stationary.Order42.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 16256) (priceK 16256) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order42.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 21) root
      (priceL 16256) (priceK 16256) tau delta 0.02 0.10)) :
    Winner (Word.canonical 21) root (priceL 16256) (priceK 16256)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order42.canonical.2.1, Stationary.Order42.canonical.1,
    root_prices, Stationary.Order42.rotations, ?_, ?_, by norm_num,
    Stationary.Order42.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order42.edges_eq]
    exact Stationary.Order42.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order42
