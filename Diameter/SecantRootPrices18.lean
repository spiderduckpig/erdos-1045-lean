module

public import Diameter.Defs
public import Diameter.SecantFamily18
public import Diameter.SecantComparison
public import Diameter.StationaryAngles18

/-!
# Stationary price tests for order 18
-/

@[expose] public section

namespace Erdos1045.Secant.Order18

open Stationary.Order18 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 56 Stationary.Order18.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 56) (priceK 56) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order18.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 9) root
      (priceL 56) (priceK 56) tau delta 0.02 0.10)) :
    Winner (Word.canonical 9) root (priceL 56) (priceK 56)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order18.canonical.2.1, Stationary.Order18.canonical.1,
    root_prices, Stationary.Order18.rotations, ?_, ?_, by norm_num,
    Stationary.Order18.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order18.edges_eq]
    exact Stationary.Order18.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order18
