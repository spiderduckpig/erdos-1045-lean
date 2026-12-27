module

public import Diameter.Defs
public import Diameter.SecantRootPrices64
public import Diameter.MatrixRoot64
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 64
-/

@[expose] public section

namespace Erdos1045.Secant.Order64

theorem winner (r : Stationary.Selected 32) (he : r.center = Stationary.Order64.center) :
    Word.GridWinner 32 r.root (priceL 2095104) (priceK 2095104) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 32)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 32)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root64.negative (r.mem_of_center he))

end Erdos1045.Secant.Order64
