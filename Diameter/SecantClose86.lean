module

public import Diameter.Defs
public import Diameter.SecantRootPrices86
public import Diameter.MatrixRoot86
public import Diameter.WordGridRegion
import Diameter.BuildAfterMatrixRoot88Input

/-!
# The stationary comparison in the grid region at order 86
-/

@[expose] public section

namespace Erdos1045.Secant.Order86

theorem winner (r : Stationary.Selected 43) (he : r.center = Stationary.Order86.center) :
    Word.GridWinner 43 r.root (priceL 268419072) (priceK 268419072) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 43)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 43)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root86.negative (r.mem_of_center he))

end Erdos1045.Secant.Order86
