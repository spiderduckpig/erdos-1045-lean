module

public import Diameter.Defs
public import Diameter.SecantRootPrices70
public import Diameter.MatrixRoot70
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 70
-/

@[expose] public section

namespace Erdos1045.Secant.Order70

theorem winner (r : Stationary.Selected 35) (he : r.center = Stationary.Order70.center) :
    Word.GridWinner 35 r.root (priceL 8384512) (priceK 8384512) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 35)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 35)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root70.negative (r.mem_of_center he))

end Erdos1045.Secant.Order70
