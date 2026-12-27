module

public import Diameter.Defs
public import Diameter.SecantRootPrices114
public import Diameter.MatrixRoot114
public import Diameter.WordGridRegion
import Diameter.BuildAfterSmallFull10

/-!
# The stationary comparison in the grid region at order 114
-/

@[expose] public section

namespace Erdos1045.Secant.Order114

theorem winner (r : Stationary.Selected 57) (he : r.center = Stationary.Order114.center) :
    Word.GridWinner 57 r.root (priceL 274877382656) (priceK 274877382656) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 57)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 57)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root114.negative (r.mem_of_center he))

end Erdos1045.Secant.Order114
