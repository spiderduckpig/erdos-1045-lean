module

public import Diameter.Defs
public import Diameter.SecantRootPrices62
public import Diameter.MatrixRoot62
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 62
-/

@[expose] public section

namespace Erdos1045.Secant.Order62

theorem winner (r : Stationary.Selected 31) (he : r.center = Stationary.Order62.center) :
    Word.GridWinner 31 r.root (priceL 1047552) (priceK 1047552) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 31)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 31)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root62.negative (r.mem_of_center he))

end Erdos1045.Secant.Order62
