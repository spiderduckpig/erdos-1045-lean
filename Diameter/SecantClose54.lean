module

public import Diameter.Defs
public import Diameter.SecantRootPrices54
public import Diameter.MatrixRoot54
public import Diameter.WordGridRegion
import Diameter.BuildGroup0426

/-!
# The stationary comparison in the grid region at order 54
-/

@[expose] public section

namespace Erdos1045.Secant.Order54

theorem winner (r : Stationary.Selected 27) (he : r.center = Stationary.Order54.center) :
    Word.GridWinner 27 r.root (priceL 261632) (priceK 261632) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 27)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 27)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root54.negative (r.mem_of_center he))

end Erdos1045.Secant.Order54
