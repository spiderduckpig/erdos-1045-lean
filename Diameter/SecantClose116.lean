module

public import Diameter.Defs
public import Diameter.SecantRootPrices116
public import Diameter.MatrixRoot116
public import Diameter.WordGridRegion
import Diameter.BuildAfterSecantClose26

/-!
# The stationary comparison in the grid region at order 116
-/

@[expose] public section

namespace Erdos1045.Secant.Order116

theorem winner (r : Stationary.Selected 58) (he : r.center = Stationary.Order116.center) :
    Word.GridWinner 58 r.root (priceL 274877382656) (priceK 274877382656) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 58)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 58)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root116.negative (r.mem_of_center he))

end Erdos1045.Secant.Order116
