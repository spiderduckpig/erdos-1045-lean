module

public import Diameter.Defs
public import Diameter.SecantRootPrices76
public import Diameter.MatrixRoot76
public import Diameter.WordGridRegion
import Diameter.BuildGroup0442

/-!
# The stationary comparison in the grid region at order 76
-/

@[expose] public section

namespace Erdos1045.Secant.Order76

theorem winner (r : Stationary.Selected 38) (he : r.center = Stationary.Order76.center) :
    Word.GridWinner 38 r.root (priceL 33546240) (priceK 33546240) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 38)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 38)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root76.negative (r.mem_of_center he))

end Erdos1045.Secant.Order76
