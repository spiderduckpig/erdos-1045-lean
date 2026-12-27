module

public import Diameter.Defs
public import Diameter.SecantRootPrices94
public import Diameter.MatrixRoot94
public import Diameter.WordGridRegion
import Diameter.BuildAfterStationaryValue100

/-!
# The stationary comparison in the grid region at order 94
-/

@[expose] public section

namespace Erdos1045.Secant.Order94

theorem winner (r : Stationary.Selected 47) (he : r.center = Stationary.Order94.center) :
    Word.GridWinner 47 r.root (priceL 2147418112) (priceK 2147418112) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 47)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 47)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root94.negative (r.mem_of_center he))

end Erdos1045.Secant.Order94
