module

public import Diameter.Defs
public import Diameter.SecantFamily46
public import Diameter.SecantComparison
public import Diameter.StationaryAngles46

/-!
# Stationary price tests for order 46
-/

@[expose] public section

namespace Erdos1045.Secant.Order46

open Stationary.Order46 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 32512 Stationary.Order46.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 32512) (priceK 32512) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order46.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 23) root
      (priceL 32512) (priceK 32512) tau delta 0.02 0.10)) :
    Winner (Word.canonical 23) root (priceL 32512) (priceK 32512)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order46.canonical.2.1, Stationary.Order46.canonical.1,
    root_prices, Stationary.Order46.rotations, ?_, ?_, by norm_num,
    Stationary.Order46.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order46.edges_eq]
    exact Stationary.Order46.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order46
