module

public import Diameter.Defs
public import Diameter.SecantFamily32
public import Diameter.SecantComparison
public import Diameter.StationaryAngles32
import Diameter.BuildAfterConvexLowCaps

/-!
# Stationary price tests for order 32
-/

@[expose] public section

namespace Erdos1045.Secant.Order32

open Stationary.Order32 (root)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem root_checked : family.checkRoot 992 Stationary.Order32.center = true :=
  by decide +kernel

theorem root_prices :
    PairTests grid (Stationary.points root) Price.Family.B Price.Family.U
      (priceL 992) (priceK 992) :=
  Price.Family.root_prices basis prices_checked root_checked Stationary.Order32.root_mem

theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 16) root
      (priceL 992) (priceK 992) tau delta 0.02 0.10)) :
    Winner (Word.canonical 16) root (priceL 992) (priceK 992)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine ⟨?_, Stationary.Order32.canonical.2.1, Stationary.Order32.canonical.1,
    root_prices, Stationary.Order32.rotations, ?_, ?_, by norm_num,
    Stationary.Order32.energy_le, hn⟩
  · rw [grid_eq_regular, ← Stationary.Order32.edges_eq]
    exact Stationary.Order32.stationary
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order32
