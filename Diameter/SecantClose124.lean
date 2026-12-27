module

public import Diameter.Defs
public import Diameter.SecantRootPrices124
public import Diameter.MatrixRoot124
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 124
-/

@[expose] public section

namespace Erdos1045.Secant.Order124

theorem winner (r : Stationary.Selected 62) (he : r.center = Stationary.Order124.center) :
    Word.GridWinner 62 r.root (priceL 2199021158400) (priceK 2199021158400) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 62)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 62)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative r he (SecantMatrix.Root124.negative (r.mem_of_center he))

end Erdos1045.Secant.Order124
