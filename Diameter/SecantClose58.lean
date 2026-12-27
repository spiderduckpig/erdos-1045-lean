module

public import Diameter.Defs
public import Diameter.SecantRootPrices58
public import Diameter.MatrixRoot58
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 58
-/

@[expose] public section

namespace Erdos1045.Secant.Order58

theorem winner (r : Stationary.Selected 29) (he : r.center = Stationary.Order58.center) :
    Word.GridWinner 29 r.root (priceL 523264) (priceK 523264) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 29)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 29)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root58.negative (r.mem_of_center he))

end Erdos1045.Secant.Order58
