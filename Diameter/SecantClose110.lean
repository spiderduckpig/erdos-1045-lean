module

public import Diameter.Defs
public import Diameter.SecantRootPrices110
public import Diameter.MatrixRoot110
public import Diameter.WordGridRegion
import Diameter.BuildGroup0441

/-!
# The stationary comparison in the grid region at order 110
-/

@[expose] public section

namespace Erdos1045.Secant.Order110

theorem winner (r : Stationary.Selected 55) (he : r.center = Stationary.Order110.center) :
    Word.GridWinner 55 r.root (priceL 68719214592) (priceK 68719214592) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 55)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 55)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root110.negative (r.mem_of_center he))

end Erdos1045.Secant.Order110
