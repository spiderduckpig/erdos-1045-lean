module

public import Diameter.Defs
public import Diameter.SecantRootPrices108
public import Diameter.MatrixRoot108
public import Diameter.WordGridRegion
import Diameter.BuildGroup0433

/-!
# The stationary comparison in the grid region at order 108
-/

@[expose] public section

namespace Erdos1045.Secant.Order108

theorem winner (r : Stationary.Selected 54) (he : r.center = Stationary.Order108.center) :
    Word.GridWinner 54 r.root (priceL 68719214592) (priceK 68719214592) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 54)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 54)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root108.negative (r.mem_of_center he))

end Erdos1045.Secant.Order108
