module

public import Diameter.Defs
public import Diameter.SecantRootPrices68
public import Diameter.MatrixRoot68
public import Diameter.WordGridRegion
import Diameter.BuildGroup0442

/-!
# The stationary comparison in the grid region at order 68
-/

@[expose] public section

namespace Erdos1045.Secant.Order68

theorem winner (r : Stationary.Selected 34) (he : r.center = Stationary.Order68.center) :
    Word.GridWinner 34 r.root (priceL 4192256) (priceK 4192256) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 34)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 34)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root68.negative (r.mem_of_center he))

end Erdos1045.Secant.Order68
