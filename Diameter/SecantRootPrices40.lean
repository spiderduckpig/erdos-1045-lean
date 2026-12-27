module

public import Diameter.Defs
public import Diameter.SecantFamily40
public import Diameter.SecantComparison
public import Diameter.StationaryAngles40

/-!
# Stationary price tests for order 40
-/

@[expose] public section

namespace Erdos1045.Secant.Order40

open Stationary.Order40 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 8064 Stationary.Order40.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 8064) (priceK 8064) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order40.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 20) root
      (priceL 8064) (priceK 8064) tau delta 0.02 0.10)) :
    Winner (Word.canonical 20) root (priceL 8064) (priceK 8064)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order40.canonical.2.1, Stationary.Order40.canonical.1,
    root_prices, Stationary.Order40.rotations, ?_, ?_, by norm_num,
    Stationary.Order40.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order40.edges_eq]
    exact Stationary.Order40.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order40
