module

public import Diameter.Defs
public import Diameter.SecantRootPrices60
public import Diameter.MatrixRoot60
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 60
-/

@[expose] public section

namespace Erdos1045.Secant.Order60

theorem winner (r : Stationary.Selected 30) (he : r.center = Stationary.Order60.center) :
    Word.GridWinner 30 r.root (priceL 1047552) (priceK 1047552) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 30)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 30)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root60.negative (r.mem_of_center he))

end Erdos1045.Secant.Order60
