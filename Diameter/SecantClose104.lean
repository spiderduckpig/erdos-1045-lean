module

public import Diameter.Defs
public import Diameter.SecantRootPrices104
public import Diameter.MatrixRoot104
public import Diameter.WordGridRegion
import Diameter.BuildAfterStationaryValue110

/-!
# The stationary comparison in the grid region at order 104
-/

@[expose] public section

namespace Erdos1045.Secant.Order104

theorem winner (r : Stationary.Selected 52) (he : r.center = Stationary.Order104.center) :
    Word.GridWinner 52 r.root (priceL 17179738112) (priceK 17179738112) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 52)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 52)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root104.negative (r.mem_of_center he))

end Erdos1045.Secant.Order104
