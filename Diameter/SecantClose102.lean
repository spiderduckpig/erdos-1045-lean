module

public import Diameter.Defs
public import Diameter.SecantRootPrices102
public import Diameter.MatrixRoot102
public import Diameter.WordGridRegion
import Diameter.BuildAfterMatrixRoot104Input

/-!
# The stationary comparison in the grid region at order 102
-/

@[expose] public section

namespace Erdos1045.Secant.Order102

theorem winner (r : Stationary.Selected 51) (he : r.center = Stationary.Order102.center) :
    Word.GridWinner 51 r.root (priceL 17179738112) (priceK 17179738112) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 51)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 51)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root102.negative (r.mem_of_center he))

end Erdos1045.Secant.Order102
