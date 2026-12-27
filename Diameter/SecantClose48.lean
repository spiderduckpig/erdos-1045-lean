module

public import Diameter.Defs
public import Diameter.SecantRootPrices48
public import Diameter.MatrixRoot48
public import Diameter.WordGridRegion
import Diameter.BuildGroup0441

/-!
# The stationary comparison in the grid region at order 48
-/

@[expose] public section

namespace Erdos1045.Secant.Order48

theorem winner (r : Stationary.Selected 24) (he : r.center = Stationary.Order48.center) :
    Word.GridWinner 24 r.root (priceL 65280) (priceK 65280) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 24)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 24)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root48.negative (r.mem_of_center he))

end Erdos1045.Secant.Order48
