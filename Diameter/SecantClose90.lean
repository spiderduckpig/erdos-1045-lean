module

public import Diameter.Defs
public import Diameter.SecantRootPrices90
public import Diameter.MatrixRoot90
public import Diameter.WordGridRegion
import Diameter.BuildAfterMatrixRoot92Input

/-!
# The stationary comparison in the grid region at order 90
-/

@[expose] public section

namespace Erdos1045.Secant.Order90

theorem winner (r : Stationary.Selected 45) (he : r.center = Stationary.Order90.center) :
    Word.GridWinner 45 r.root (priceL 1073709056) (priceK 1073709056) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 45)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 45)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root90.negative (r.mem_of_center he))

end Erdos1045.Secant.Order90
