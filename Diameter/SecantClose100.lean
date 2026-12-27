module

public import Diameter.Defs
public import Diameter.SecantRootPrices100
public import Diameter.MatrixRoot100
public import Diameter.WordGridRegion
import Diameter.BuildAfterMatrixRoot102Input

/-!
# The stationary comparison in the grid region at order 100
-/

@[expose] public section

namespace Erdos1045.Secant.Order100

theorem winner (r : Stationary.Selected 50) (he : r.center = Stationary.Order100.center) :
    Word.GridWinner 50 r.root (priceL 8589803520) (priceK 8589803520) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 50)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 50)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root100.negative (r.mem_of_center he))

end Erdos1045.Secant.Order100
