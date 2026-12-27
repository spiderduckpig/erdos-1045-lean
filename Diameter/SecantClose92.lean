module

public import Diameter.Defs
public import Diameter.SecantRootPrices92
public import Diameter.MatrixRoot92
public import Diameter.WordGridRegion
import Diameter.BuildAfterStationaryValue96

/-!
# The stationary comparison in the grid region at order 92
-/

@[expose] public section

namespace Erdos1045.Secant.Order92

theorem winner (r : Stationary.Selected 46) (he : r.center = Stationary.Order92.center) :
    Word.GridWinner 46 r.root (priceL 1073709056) (priceK 1073709056) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 46)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 46)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root92.negative (r.mem_of_center he))

end Erdos1045.Secant.Order92
