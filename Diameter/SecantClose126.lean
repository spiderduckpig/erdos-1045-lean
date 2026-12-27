module

public import Diameter.Defs
public import Diameter.SecantRootPrices126
public import Diameter.MatrixRoot126
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 126
-/

@[expose] public section

namespace Erdos1045.Secant.Order126

theorem winner (r : Stationary.Selected 63) (he : r.center = Stationary.Order126.center) :
    Word.GridWinner 63 r.root (priceL 4398044413952) (priceK 4398044413952) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 63)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 63)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root126.negative (r.mem_of_center he))

end Erdos1045.Secant.Order126
