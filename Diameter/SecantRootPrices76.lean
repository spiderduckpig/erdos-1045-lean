module

public import Diameter.Defs
public import Diameter.SecantFamily76
public import Diameter.StationaryCenter
public import Diameter.StationaryCenter76
import Diameter.BuildAfterStationaryValue56

/-!
# Secant prices on the stationary neighborhood at order 76
-/

@[expose] public section

namespace Erdos1045.Secant.Order76

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem root_checked : family.checkRoot 33546240 Stationary.Order76.center = true := by decide +kernel

variable (r : Stationary.Selected 38) (he : r.center = Stationary.Order76.center)

include he in
theorem root_prices :
    PairTests grid (Stationary.points r.root) Price.Family.B Price.Family.U
      (priceL 33546240) (priceK 33546240) :=
  Price.Family.root_prices basis prices_checked root_checked (r.mem_of_center he)

include he in
theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 38) r.root
      (priceL 33546240) (priceK 33546240) tau delta 0.02 0.10)) :
    Winner (Word.canonical 38) r.root (priceL 33546240) (priceK 33546240)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine r.winner (root_prices r he) ?_ ?_ hn
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order76
