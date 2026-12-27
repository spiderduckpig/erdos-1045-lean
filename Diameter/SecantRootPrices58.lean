module

public import Diameter.Defs
public import Diameter.SecantFamily58
public import Diameter.StationaryCenter
public import Diameter.StationaryCenter58
import Diameter.BuildAfterSecantRootPrices102

/-!
# Secant prices on the stationary neighborhood at order 58
-/

@[expose] public section

namespace Erdos1045.Secant.Order58

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem root_checked : family.checkRoot 523264 Stationary.Order58.center = true := by decide +kernel

variable (r : Stationary.Selected 29) (he : r.center = Stationary.Order58.center)

include he in
theorem root_prices :
    PairTests grid (Stationary.points r.root) Price.Family.B Price.Family.U
      (priceL 523264) (priceK 523264) :=
  Price.Family.root_prices basis prices_checked root_checked (r.mem_of_center he)

include he in
theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 29) r.root
      (priceL 523264) (priceK 523264) tau delta 0.02 0.10)) :
    Winner (Word.canonical 29) r.root (priceL 523264) (priceK 523264)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine r.winner (root_prices r he) ?_ ?_ hn
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order58
