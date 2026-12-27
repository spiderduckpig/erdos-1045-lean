module

public import Diameter.Defs
public import Diameter.SecantRootPrices98
public import Diameter.MatrixRoot98
public import Diameter.WordGridRegion
import Diameter.BuildAfterMatrixRoot100Input

/-!
# The stationary comparison in the grid region at order 98
-/

@[expose] public section

namespace Erdos1045.Secant.Order98

theorem winner (r : Stationary.Selected 49) (he : r.center = Stationary.Order98.center) :
    Word.GridWinner 49 r.root (priceL 4294901760) (priceK 4294901760) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 49)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 49)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root98.negative (r.mem_of_center he))

end Erdos1045.Secant.Order98
