module

public import Diameter.Defs
public import Diameter.SecantRootPrices72
public import Diameter.MatrixRoot72
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 72
-/

@[expose] public section

namespace Erdos1045.Secant.Order72

theorem winner (r : Stationary.Selected 36) (he : r.center = Stationary.Order72.center) :
    Word.GridWinner 36 r.root (priceL 16773120) (priceK 16773120) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 36)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 36)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root72.negative (r.mem_of_center he))

end Erdos1045.Secant.Order72
