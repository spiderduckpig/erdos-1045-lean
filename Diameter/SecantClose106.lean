module

public import Diameter.Defs
public import Diameter.SecantRootPrices106
public import Diameter.MatrixRoot106
public import Diameter.WordGridRegion
import Diameter.BuildAfterMatrixRoot108Input

/-!
# The stationary comparison in the grid region at order 106
-/

@[expose] public section

namespace Erdos1045.Secant.Order106

theorem winner (r : Stationary.Selected 53) (he : r.center = Stationary.Order106.center) :
    Word.GridWinner 53 r.root (priceL 34359476224) (priceK 34359476224) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 53)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 53)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root106.negative (r.mem_of_center he))

end Erdos1045.Secant.Order106
