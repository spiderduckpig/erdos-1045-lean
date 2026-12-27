module

public import Diameter.Defs
public import Diameter.SecantRootPrices96
public import Diameter.MatrixRoot96
public import Diameter.WordGridRegion
import Diameter.BuildAfterStationaryValue102

/-!
# The stationary comparison in the grid region at order 96
-/

@[expose] public section

namespace Erdos1045.Secant.Order96

theorem winner (r : Stationary.Selected 48) (he : r.center = Stationary.Order96.center) :
    Word.GridWinner 48 r.root (priceL 4294901760) (priceK 4294901760) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 48)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 48)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root96.negative (r.mem_of_center he))

end Erdos1045.Secant.Order96
