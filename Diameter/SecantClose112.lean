module

public import Diameter.Defs
public import Diameter.SecantRootPrices112
public import Diameter.MatrixRoot112
public import Diameter.WordGridRegion
import Diameter.BuildAfterSecantClose24

/-!
# The stationary comparison in the grid region at order 112
-/

@[expose] public section

namespace Erdos1045.Secant.Order112

theorem winner (r : Stationary.Selected 56) (he : r.center = Stationary.Order112.center) :
    Word.GridWinner 56 r.root (priceL 137438429184) (priceK 137438429184) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 56)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 56)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root112.negative (r.mem_of_center he))

end Erdos1045.Secant.Order112
