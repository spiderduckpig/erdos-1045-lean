module

public import Diameter.Defs
public import Diameter.SecantRootPrices80
public import Diameter.MatrixRoot80
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 80
-/

@[expose] public section

namespace Erdos1045.Secant.Order80

theorem winner (r : Stationary.Selected 40) (he : r.center = Stationary.Order80.center) :
    Word.GridWinner 40 r.root (priceL 67100672) (priceK 67100672) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 40)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 40)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root80.negative (r.mem_of_center he))

end Erdos1045.Secant.Order80
