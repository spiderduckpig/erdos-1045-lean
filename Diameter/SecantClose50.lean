module

public import Diameter.Defs
public import Diameter.SecantRootPrices50
public import Diameter.MatrixRoot50
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 50
-/

@[expose] public section

namespace Erdos1045.Secant.Order50

theorem winner (r : Stationary.Selected 25) (he : r.center = Stationary.Order50.center) :
    Word.GridWinner 25 r.root (priceL 65280) (priceK 65280) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 25)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 25)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root50.negative (r.mem_of_center he))

end Erdos1045.Secant.Order50
