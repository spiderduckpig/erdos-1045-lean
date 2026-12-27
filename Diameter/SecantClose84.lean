module

public import Diameter.Defs
public import Diameter.SecantRootPrices84
public import Diameter.MatrixRoot84
public import Diameter.WordGridRegion
import Diameter.BuildAfterMatrixRoot86Input

/-!
# The stationary comparison in the grid region at order 84
-/

@[expose] public section

namespace Erdos1045.Secant.Order84

theorem winner (r : Stationary.Selected 42) (he : r.center = Stationary.Order84.center) :
    Word.GridWinner 42 r.root (priceL 268419072) (priceK 268419072) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 42)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 42)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root84.negative (r.mem_of_center he))

end Erdos1045.Secant.Order84
