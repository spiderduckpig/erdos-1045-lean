module

public import Diameter.Defs
public import Diameter.SecantRootPrices56
public import Diameter.MatrixRoot56
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 56
-/

@[expose] public section

namespace Erdos1045.Secant.Order56

theorem winner (r : Stationary.Selected 28) (he : r.center = Stationary.Order56.center) :
    Word.GridWinner 28 r.root (priceL 261632) (priceK 261632) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 28)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 28)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root56.negative (r.mem_of_center he))

end Erdos1045.Secant.Order56
