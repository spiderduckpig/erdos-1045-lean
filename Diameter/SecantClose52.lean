module

public import Diameter.Defs
public import Diameter.SecantRootPrices52
public import Diameter.MatrixRoot52
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 52
-/

@[expose] public section

namespace Erdos1045.Secant.Order52

theorem winner (r : Stationary.Selected 26) (he : r.center = Stationary.Order52.center) :
    Word.GridWinner 26 r.root (priceL 130560) (priceK 130560) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 26)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 26)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root52.negative (r.mem_of_center he))

end Erdos1045.Secant.Order52
