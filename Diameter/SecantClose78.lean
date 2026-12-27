module

public import Diameter.Defs
public import Diameter.SecantRootPrices78
public import Diameter.MatrixRoot78
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 78
-/

@[expose] public section

namespace Erdos1045.Secant.Order78

theorem winner (r : Stationary.Selected 39) (he : r.center = Stationary.Order78.center) :
    Word.GridWinner 39 r.root (priceL 67100672) (priceK 67100672) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 39)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 39)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root78.negative (r.mem_of_center he))

end Erdos1045.Secant.Order78
