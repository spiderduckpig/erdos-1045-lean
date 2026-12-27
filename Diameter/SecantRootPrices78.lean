module

public import Diameter.Defs
public import Diameter.SecantFamily78
public import Diameter.StationaryCenter
public import Diameter.StationaryCenter78
import Diameter.BuildAfterSecantClose70

/-!
# Secant prices on the stationary neighborhood at order 78
-/

@[expose] public section

namespace Erdos1045.Secant.Order78

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem root_checked : family.checkRoot 67100672 Stationary.Order78.center = true := by decide +kernel

variable (r : Stationary.Selected 39) (he : r.center = Stationary.Order78.center)

include he in
theorem root_prices :
    PairTests grid (Stationary.points r.root) Price.Family.B Price.Family.U
      (priceL 67100672) (priceK 67100672) :=
  Price.Family.root_prices basis prices_checked root_checked (r.mem_of_center he)

include he in
theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 39) r.root
      (priceL 67100672) (priceK 67100672) tau delta 0.02 0.10)) :
    Winner (Word.canonical 39) r.root (priceL 67100672) (priceK 67100672)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine r.winner (root_prices r he) ?_ ?_ hn
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order78
