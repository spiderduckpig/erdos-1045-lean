module

public import Diameter.Defs
public import Diameter.SecantRootPrices88
public import Diameter.MatrixRoot88
public import Diameter.WordGridRegion
import Diameter.BuildAfterStationaryValue92

/-!
# The stationary comparison in the grid region at order 88
-/

@[expose] public section

namespace Erdos1045.Secant.Order88

theorem winner (r : Stationary.Selected 44) (he : r.center = Stationary.Order88.center) :
    Word.GridWinner 44 r.root (priceL 536838144) (priceK 536838144) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 44)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 44)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root88.negative (r.mem_of_center he))

end Erdos1045.Secant.Order88
