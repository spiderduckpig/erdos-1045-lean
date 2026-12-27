module

public import Diameter.Defs
public import Diameter.SecantFamily102
public import Diameter.StationaryCenter
public import Diameter.StationaryCenter102
import Diameter.BuildAfterSecantRootPrices100

/-!
# Secant prices on the stationary neighborhood at order 102
-/

@[expose] public section

namespace Erdos1045.Secant.Order102

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem root_checked : family.checkRoot 17179738112 Stationary.Order102.center = true := by decide +kernel

variable (r : Stationary.Selected 51) (he : r.center = Stationary.Order102.center)

include he in
theorem root_prices :
    PairTests grid (Stationary.points r.root) Price.Family.B Price.Family.U
      (priceL 17179738112) (priceK 17179738112) :=
  Price.Family.root_prices basis prices_checked root_checked (r.mem_of_center he)

include he in
theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 51) r.root
      (priceL 17179738112) (priceK 17179738112) tau delta 0.02 0.10)) :
    Winner (Word.canonical 51) r.root (priceL 17179738112) (priceK 17179738112)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine r.winner (root_prices r he) ?_ ?_ hn
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order102
