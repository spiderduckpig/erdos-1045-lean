module

public import Diameter.Defs
public import Diameter.SecantFamily88
public import Diameter.StationaryCenter
public import Diameter.StationaryCenter88
import Diameter.BuildAfterSecantClose74

/-!
# Secant prices on the stationary neighborhood at order 88
-/

@[expose] public section

namespace Erdos1045.Secant.Order88

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem root_checked : family.checkRoot 536838144 Stationary.Order88.center = true := by decide +kernel

variable (r : Stationary.Selected 44) (he : r.center = Stationary.Order88.center)

include he in
theorem root_prices :
    PairTests grid (Stationary.points r.root) Price.Family.B Price.Family.U
      (priceL 536838144) (priceK 536838144) :=
  Price.Family.root_prices basis prices_checked root_checked (r.mem_of_center he)

include he in
theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 44) r.root
      (priceL 536838144) (priceK 536838144) tau delta 0.02 0.10)) :
    Winner (Word.canonical 44) r.root (priceL 536838144) (priceK 536838144)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine r.winner (root_prices r he) ?_ ?_ hn
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order88
