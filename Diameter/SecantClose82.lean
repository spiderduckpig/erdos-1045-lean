module

public import Diameter.Defs
public import Diameter.SecantRootPrices82
public import Diameter.MatrixRoot82
public import Diameter.WordGridRegion
import Diameter.BuildGroup0442

/-!
# The stationary comparison in the grid region at order 82
-/

@[expose] public section

namespace Erdos1045.Secant.Order82

theorem winner (r : Stationary.Selected 41) (he : r.center = Stationary.Order82.center) :
    Word.GridWinner 41 r.root (priceL 134201344) (priceK 134201344) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 41)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 41)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root82.negative (r.mem_of_center he))

end Erdos1045.Secant.Order82
