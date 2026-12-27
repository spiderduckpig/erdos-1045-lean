module

public import Diameter.Defs
public import Diameter.SecantRootPrices122
public import Diameter.MatrixRoot122
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 122
-/

@[expose] public section

namespace Erdos1045.Secant.Order122

theorem winner (r : Stationary.Selected 61) (he : r.center = Stationary.Order122.center) :
    Word.GridWinner 61 r.root (priceL 1099510579200) (priceK 1099510579200) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 61)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 61)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root122.negative (r.mem_of_center he))

end Erdos1045.Secant.Order122
