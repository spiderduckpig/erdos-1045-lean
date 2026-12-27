module

public import Diameter.Defs
public import Diameter.SecantRootPrices120
public import Diameter.MatrixRoot120
public import Diameter.WordGridRegion
import Diameter.BuildAfterSecantFinal28

/-!
# The stationary comparison in the grid region at order 120
-/

@[expose] public section

namespace Erdos1045.Secant.Order120

theorem winner (r : Stationary.Selected 60) (he : r.center = Stationary.Order120.center) :
    Word.GridWinner 60 r.root (priceL 1099510579200) (priceK 1099510579200) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 60)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 60)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root120.negative (r.mem_of_center he))

end Erdos1045.Secant.Order120
