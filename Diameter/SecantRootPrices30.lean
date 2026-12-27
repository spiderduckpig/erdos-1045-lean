module

public import Diameter.Defs
public import Diameter.SecantFamily30
public import Diameter.SecantComparison
public import Diameter.StationaryAngles30
import Diameter.BuildGroup0407

/-!
# Stationary price tests for order 30
-/

@[expose] public section

namespace Erdos1045.Secant.Order30

open Stationary.Order30 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 992 Stationary.Order30.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 992) (priceK 992) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order30.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 15) root
      (priceL 992) (priceK 992) tau delta 0.02 0.10)) :
    Winner (Word.canonical 15) root (priceL 992) (priceK 992)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order30.canonical.2.1, Stationary.Order30.canonical.1,
    root_prices, Stationary.Order30.rotations, ?_, ?_, by norm_num,
    Stationary.Order30.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order30.edges_eq]
    exact Stationary.Order30.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order30
