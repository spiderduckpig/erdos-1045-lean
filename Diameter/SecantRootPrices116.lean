module

public import Diameter.Defs
public import Diameter.SecantFamily116
public import Diameter.StationaryCenter
public import Diameter.StationaryCenter116
import Diameter.BuildAfterStationaryValue28

/-!
# Secant prices on the stationary neighborhood at order 116
-/

@[expose] public section

namespace Erdos1045.Secant.Order116

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem root_checked : family.checkRoot 274877382656 Stationary.Order116.center = true := by decide +kernel

variable (r : Stationary.Selected 58) (he : r.center = Stationary.Order116.center)

include he in
theorem root_prices :
    PairTests grid (Stationary.points r.root) Price.Family.B Price.Family.U
      (priceL 274877382656) (priceK 274877382656) :=
  Price.Family.root_prices basis prices_checked root_checked (r.mem_of_center he)

include he in
theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 58) r.root
      (priceL 274877382656) (priceK 274877382656) tau delta 0.02 0.10)) :
    Winner (Word.canonical 58) r.root (priceL 274877382656) (priceK 274877382656)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine r.winner (root_prices r he) ?_ ?_ hn
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order116
