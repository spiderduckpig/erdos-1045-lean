module

public import Diameter.Defs
public import Diameter.SecantFamily44
public import Diameter.SecantComparison
public import Diameter.StationaryAngles44

/-!
# Stationary price tests for order 44
-/

@[expose] public section

namespace Erdos1045.Secant.Order44

open Stationary.Order44 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 16256 Stationary.Order44.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 16256) (priceK 16256) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order44.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 22) root
      (priceL 16256) (priceK 16256) tau delta 0.02 0.10)) :
    Winner (Word.canonical 22) root (priceL 16256) (priceK 16256)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order44.canonical.2.1, Stationary.Order44.canonical.1,
    root_prices, Stationary.Order44.rotations, ?_, ?_, by norm_num,
    Stationary.Order44.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order44.edges_eq]
    exact Stationary.Order44.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order44
