module

public import Diameter.Defs
public import Diameter.SecantFamily34
public import Diameter.SecantComparison
public import Diameter.StationaryAngles34

/-!
# Stationary price tests for order 34
-/

@[expose] public section

namespace Erdos1045.Secant.Order34

open Stationary.Order34 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 1984 Stationary.Order34.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 1984) (priceK 1984) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order34.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 17) root
      (priceL 1984) (priceK 1984) tau delta 0.02 0.10)) :
    Winner (Word.canonical 17) root (priceL 1984) (priceK 1984)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order34.canonical.2.1, Stationary.Order34.canonical.1,
    root_prices, Stationary.Order34.rotations, ?_, ?_, by norm_num,
    Stationary.Order34.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order34.edges_eq]
    exact Stationary.Order34.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order34
