module

public import Diameter.Defs
public import Diameter.SecantRootPrices74
public import Diameter.MatrixRoot74
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 74
-/

@[expose] public section

namespace Erdos1045.Secant.Order74

theorem winner (r : Stationary.Selected 37) (he : r.center = Stationary.Order74.center) :
    Word.GridWinner 37 r.root (priceL 16773120) (priceK 16773120) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 37)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 37)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root74.negative (r.mem_of_center he))

end Erdos1045.Secant.Order74
