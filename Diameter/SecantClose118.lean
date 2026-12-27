module

public import Diameter.Defs
public import Diameter.SecantRootPrices118
public import Diameter.MatrixRoot118
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 118
-/

@[expose] public section

namespace Erdos1045.Secant.Order118

theorem winner (r : Stationary.Selected 59) (he : r.center = Stationary.Order118.center) :
    Word.GridWinner 59 r.root (priceL 549754765312) (priceK 549754765312) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 59)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 59)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root118.negative (r.mem_of_center he))

end Erdos1045.Secant.Order118
