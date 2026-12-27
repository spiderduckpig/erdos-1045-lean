module

public import Diameter.Defs
public import Diameter.SecantFamily26
public import Diameter.SecantComparison
public import Diameter.StationaryAngles26

/-!
# Stationary price tests for order 26
-/

@[expose] public section

namespace Erdos1045.Secant.Order26

open Stationary.Order26 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 240 Stationary.Order26.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 240) (priceK 240) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order26.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 13) root
      (priceL 240) (priceK 240) tau delta 0.02 0.10)) :
    Winner (Word.canonical 13) root (priceL 240) (priceK 240)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order26.canonical.2.1, Stationary.Order26.canonical.1,
    root_prices, Stationary.Order26.rotations, ?_, ?_, by norm_num,
    Stationary.Order26.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order26.edges_eq]
    exact Stationary.Order26.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order26
