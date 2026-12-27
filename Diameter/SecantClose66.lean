module

public import Diameter.Defs
public import Diameter.SecantRootPrices66
public import Diameter.MatrixRoot66
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 66
-/

@[expose] public section

namespace Erdos1045.Secant.Order66

theorem winner (r : Stationary.Selected 33) (he : r.center = Stationary.Order66.center) :
    Word.GridWinner 33 r.root (priceL 4192256) (priceK 4192256) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 33)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 33)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root66.negative (r.mem_of_center he))

end Erdos1045.Secant.Order66
