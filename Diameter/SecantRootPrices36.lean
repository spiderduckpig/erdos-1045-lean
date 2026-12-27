module

public import Diameter.Defs
public import Diameter.SecantFamily36
public import Diameter.SecantComparison
public import Diameter.StationaryAngles36
import Diameter.BuildGroup0378

/-!
# Stationary price tests for order 36
-/

@[expose] public section

namespace Erdos1045.Secant.Order36

open Stationary.Order36 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 4032 Stationary.Order36.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 4032) (priceK 4032) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order36.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 18) root
      (priceL 4032) (priceK 4032) tau delta 0.02 0.10)) :
    Winner (Word.canonical 18) root (priceL 4032) (priceK 4032)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order36.canonical.2.1, Stationary.Order36.canonical.1,
    root_prices, Stationary.Order36.rotations, ?_, ?_, by norm_num,
    Stationary.Order36.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order36.edges_eq]
    exact Stationary.Order36.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order36
