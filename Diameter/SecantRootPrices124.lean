module

public import Diameter.Defs
public import Diameter.SecantFamily124
public import Diameter.StationaryCenter
public import Diameter.StationaryCenter124
import Diameter.BuildAfterStationaryValue68

/-!
# Secant prices on the stationary neighborhood at order 124
-/

@[expose] public section

namespace Erdos1045.Secant.Order124

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem root_checked : family.checkRoot 2199021158400 Stationary.Order124.center = true := by decide +kernel

variable (r : Stationary.Selected 62) (he : r.center = Stationary.Order124.center)

include he in
theorem root_prices :
    PairTests grid (Stationary.points r.root) Price.Family.B Price.Family.U
      (priceL 2199021158400) (priceK 2199021158400) :=
  Price.Family.root_prices basis prices_checked root_checked (r.mem_of_center he)

include he in
theorem winner_of_negative
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical 62) r.root
      (priceL 2199021158400) (priceK 2199021158400) tau delta 0.02 0.10)) :
    Winner (Word.canonical 62) r.root (priceL 2199021158400) (priceK 2199021158400)
      Price.Family.B Price.Family.U tau delta 0.02 0.10 := by
  refine r.winner (root_prices r he) ?_ ?_ hn
  · norm_num [tau]
  · apply lt_trans _ Real.pi_gt_three
    norm_num [tau, delta]

end Erdos1045.Secant.Order124
